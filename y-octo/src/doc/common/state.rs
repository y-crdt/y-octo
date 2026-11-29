use std::ops::{Deref, DerefMut};

use super::{
    Client, ClientMap, Clock, CrdtRead, CrdtReader, CrdtWrite, CrdtWriter, HASHMAP_SAFE_CAPACITY, HashMapExt, Id,
    JwstCodecResult,
};
use crate::JwstCodecError;

#[cold]
#[inline(never)]
fn sv_varint_err_rem(input: &[u8]) -> usize {
    let (count_u64, mut pos) = match y_octo_core::varint::decode_var_u64(input) {
        Ok(v) => v,
        Err(_) => return input.len(),
    };
    let Ok(count) = usize::try_from(count_u64) else {
        return input.len();
    };
    for _ in 0..count {
        let client_pos = pos;
        match y_octo_core::varint::decode_var_u64(&input[pos..]) {
            Ok((_, used)) => pos += used,
            Err(_) => return input.len() - client_pos,
        }
        let clock_pos = pos;
        match y_octo_core::varint::decode_var_u64(&input[pos..]) {
            Ok((_, used)) => pos += used,
            Err(_) => return input.len() - clock_pos,
        }
    }
    input.len() - pos
}

#[derive(Default, Debug, PartialEq, Clone)]
pub struct StateVector(ClientMap<Clock>);

impl StateVector {
    #[inline]
    pub(crate) fn with_capacity(capacity: usize) -> Self {
        Self(ClientMap::with_capacity(capacity))
    }

    pub fn set_max(&mut self, client: Client, clock: Clock) {
        self.entry(client)
            .and_modify(|m_clock| {
                if *m_clock < clock {
                    *m_clock = clock;
                }
            })
            .or_insert(clock);
    }

    pub fn get(&self, client: &Client) -> Clock {
        *self.0.get(client).unwrap_or(&0)
    }

    pub fn contains(&self, id: &Id) -> bool {
        id.clock <= self.get(&id.client)
    }

    pub fn set_min(&mut self, client: Client, clock: Clock) {
        self.entry(client)
            .and_modify(|m_clock| {
                if *m_clock > clock {
                    *m_clock = clock;
                }
            })
            .or_insert(clock);
    }

    pub fn iter(&self) -> impl Iterator<Item = (&Client, &Clock)> {
        self.0.iter()
    }

    pub fn merge_with(&mut self, other: &Self) {
        for (client, clock) in other.iter() {
            self.set_min(*client, *clock);
        }
    }

    /// Encodes the state vector in the Yjs V1 format (clients in descending
    /// order, as Yjs `writeStateVector` writes them).
    pub fn encode_v1(&self) -> JwstCodecResult<Vec<u8>> {
        let mut encoder = crate::doc::RawEncoder::default();
        self.write(&mut encoder)?;
        Ok(encoder.into_inner())
    }

    /// Decodes a Yjs V1 state vector that takes the whole `buffer`.
    pub fn decode_v1<T: AsRef<[u8]>>(buffer: T) -> JwstCodecResult<Self> {
        struct MapSink(ClientMap<Clock>);

        impl y_octo_core::decoder_v1::SvSink for MapSink {
            #[inline]
            fn on_sv_len(&mut self, count: usize) -> Result<(), y_octo_core::CodecError> {
                self.0.reserve(count.min(HASHMAP_SAFE_CAPACITY));
                Ok(())
            }

            #[inline]
            fn on_sv_entry(&mut self, client: u64, clock: u64) -> Result<(), y_octo_core::CodecError> {
                self.0.insert(client, clock);
                Ok(())
            }
        }

        let input = buffer.as_ref();
        let mut sink = MapSink(ClientMap::default());
        let end = y_octo_core::decoder_v1::read_state_vector_v1_with(input, 0, &mut sink).map_err(|err| match err {
            y_octo_core::CodecError::CountTooLarge(_) => {
                let (count_u64, used) = y_octo_core::varint::decode_var_u64(input).unwrap_or((u64::MAX, 0));
                let remaining = input.len() - used;
                JwstCodecError::IncompleteDocument(format!(
                    "state vector declares {count_u64} entries but has only {remaining} bytes left"
                ))
            }
            y_octo_core::CodecError::UnexpectedEof => {
                let rem = sv_varint_err_rem(input);
                JwstCodecError::UpdateInvalid(nom::Err::Incomplete(nom::Needed::new(rem + 1)))
            }
            y_octo_core::CodecError::VarintOverflow => {
                let rem = sv_varint_err_rem(input);
                JwstCodecError::UpdateInvalid(nom::Err::Failure(nom::error::Error::new(
                    rem,
                    nom::error::ErrorKind::TooLarge,
                )))
            }
            y_octo_core::CodecError::ResourceLimit(_) => {
                JwstCodecError::IncompleteDocument("state vector too large".into())
            }
            other => match crate::doc::codec::decoder::v1::map_core_error(other) {
                crate::doc::codec::decoder::v1::Error::Codec(e) => e,
                crate::doc::codec::decoder::v1::Error::Resource(name) => {
                    JwstCodecError::IncompleteDocument(format!("{name} exceeds limit"))
                }
            },
        })?;
        let remaining = input.len() - end;
        if remaining != 0 {
            return Err(JwstCodecError::UpdateNotFullyConsumed(remaining));
        }
        sink.0.shrink_to_fit();
        Ok(Self(sink.0))
    }
}

impl Deref for StateVector {
    type Target = ClientMap<Clock>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl DerefMut for StateVector {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<const N: usize> From<[(Client, Clock); N]> for StateVector {
    fn from(value: [(Client, Clock); N]) -> Self {
        let mut map = ClientMap::with_capacity(N);

        for (client, clock) in value {
            map.insert(client, clock);
        }

        Self(map)
    }
}

impl<R: CrdtReader> CrdtRead<R> for StateVector {
    fn read(decoder: &mut R) -> JwstCodecResult<Self> {
        let len = decoder.read_var_u64()?;
        // every entry takes at least two bytes (client and clock); `as usize`
        // alone would truncate the count on 32-bit targets
        if len > decoder.len() / 2 {
            return Err(JwstCodecError::IncompleteDocument(format!(
                "state vector declares {len} entries but has only {} bytes left",
                decoder.len()
            )));
        }
        let len =
            usize::try_from(len).map_err(|_| JwstCodecError::IncompleteDocument("state vector too large".into()))?;

        // See: [HASHMAP_SAFE_CAPACITY]
        let mut map = ClientMap::with_capacity(len.min(HASHMAP_SAFE_CAPACITY));
        for _ in 0..len {
            let client = decoder.read_var_u64()?;
            let clock = decoder.read_var_u64()?;
            map.insert(client, clock);
        }

        map.shrink_to_fit();
        Ok(Self(map))
    }
}

impl<W: CrdtWriter> CrdtWrite<W> for StateVector {
    fn write(&self, encoder: &mut W) -> JwstCodecResult {
        encoder.write_var_u64(self.len() as u64)?;

        // clients in descending order like Yjs, `Update::write` and
        // `DeleteSet::write`, so equal states encode to equal bytes
        let mut entries = self.iter().map(|(client, clock)| (*client, *clock)).collect::<Vec<_>>();
        entries.sort_by_key(|entry| std::cmp::Reverse(entry.0));
        for (client, clock) in entries {
            encoder.write_var_u64(client)?;
            encoder.write_var_u64(clock)?;
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{RawDecoder, RawEncoder};

    #[test]
    fn test_state_vector_basic() {
        let mut state_vector = StateVector::from([(1, 1), (2, 2), (3, 3)]);
        assert_eq!(state_vector.len(), 3);
        assert_eq!(state_vector.get(&1), 1);

        state_vector.set_min(1, 0);
        assert_eq!(state_vector.get(&1), 0);

        state_vector.set_max(1, 4);
        assert_eq!(state_vector.get(&1), 4);

        // set inexistent client
        state_vector.set_max(4, 1);
        assert_eq!(state_vector.get(&4), 1);

        // same client with larger clock
        assert!(!state_vector.contains(&(1, 5).into()));
    }

    #[test]
    fn test_state_vector_merge() {
        let mut state_vector = StateVector::from([(1, 1), (2, 2), (3, 3)]);
        let other_state_vector = StateVector::from([(1, 5), (2, 6), (3, 7)]);
        state_vector.merge_with(&other_state_vector);
        assert_eq!(state_vector, StateVector::from([(3, 3), (1, 1), (2, 2)]));
    }

    #[test]
    fn test_state_vector_rejects_count_beyond_input() {
        // declares u64::MAX entries in a 12 byte buffer
        let mut buffer = vec![0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01];
        buffer.extend_from_slice(&[1, 1]);
        assert!(matches!(
            StateVector::read(&mut RawDecoder::new(&buffer)),
            Err(JwstCodecError::IncompleteDocument(_))
        ));

        let state = StateVector::from([(1, 2), (3, 4)]);
        let mut encoder = RawEncoder::default();
        state.write(&mut encoder).unwrap();
        assert_eq!(
            StateVector::read(&mut RawDecoder::new(&encoder.into_inner())).unwrap(),
            state
        );
    }

    #[test]
    fn test_state_vector_v1_codec() {
        let state = StateVector::from([(1, 2), (7, 4)]);
        let encoded = state.encode_v1().unwrap();
        assert_eq!(encoded, vec![2, 7, 4, 1, 2]);
        assert_eq!(StateVector::decode_v1(&encoded).unwrap(), state);

        let mut trailing = encoded;
        trailing.push(0);
        assert_eq!(
            StateVector::decode_v1(&trailing),
            Err(JwstCodecError::UpdateNotFullyConsumed(1))
        );
    }

    #[test]
    fn test_state_vector_v1_error_details() {
        let cases = [
            vec![],            // empty header eof
            vec![0x80],        // partial header eof
            vec![0xff; 12],    // header varint overflow
            vec![2, 7, 1, 99], // count exceeds remaining bytes
            vec![1, 0x80, 0],  /* client varint eof at non-zero
                                * offset */
            vec![1, 7, 0x80], // clock varint eof at non-zero offset
            vec![1, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 2, 0], // client overflow
            vec![1, 7, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 2], // clock overflow
        ];
        for buf in &cases {
            let expected = StateVector::read(&mut RawDecoder::new(buf)).unwrap_err();
            let actual = StateVector::decode_v1(buf).unwrap_err();
            assert_eq!(actual, expected, "mismatch on {buf:?}");
        }
    }
}
