//! Value units (pool-sol-unit, from relayer stage 8). A value `v` in the proved statement means `v * unit` base units
//! of the pool's token, with `unit = 10^(decimals - 3)` for a mint of more than 3 decimals and 1 otherwise: the smallest
//! amount is 0.001 token (USDC, 6 decimals: 1,000 base units; SOL, 9 decimals: 1,000,000 lamports) and a note holds at
//! most 2^30 - 1 units, about 1.07 million tokens. The Pool refuses at initialisation mints above 13 decimals.
//! The Pool derives the same unit from the pool's own mint at every token site (`aspis_pool::value_unit_from_decimals`);
//! this module is the wallet-side copy of that rule for user amounts. A user amount that is not a whole number of units
//! is rejected, never rounded.
use crate::Error;
use aspis_statement::VALUE_LIMIT;

/// Base units per statement value for a mint of `decimals` (rejects decimals above 18, as the Pool does).
pub fn value_unit(decimals: u8) -> Result<u64, Error> {
    aspis_pool::value_unit_from_decimals(decimals).map_err(|_| Error::InvalidValue)
}

/// Token base units moved by a statement value (checked; overflow is an error).
pub fn value_to_base_units(value: u32, decimals: u8) -> Result<u64, Error> {
    u64::from(value).checked_mul(value_unit(decimals)?).ok_or(Error::InvalidValue)
}

/// Statement value for a user amount in base units. Rejects zero, an amount that is not a multiple of the unit, and a
/// value of `VALUE_LIMIT` or more.
pub fn base_units_to_value(base: u64, decimals: u8) -> Result<u32, Error> {
    let unit = value_unit(decimals)?;
    if base == 0 || base % unit != 0 {
        return Err(Error::InvalidValue);
    }
    let value = base / unit;
    if value >= u64::from(VALUE_LIMIT) {
        return Err(Error::InvalidValue);
    }
    u32::try_from(value).map_err(|_| Error::InvalidValue)
}

/// The token amount a statement value stands for, as a decimal string in whole tokens (`value * unit / 10^decimals`).
pub fn format_token_amount(value: u32, decimals: u8) -> Result<String, Error> {
    let base = value_to_base_units(value, decimals)?;
    let scale = 10u64.checked_pow(u32::from(decimals)).ok_or(Error::InvalidValue)?;
    let (whole, frac) = (base / scale, base % scale);
    if frac == 0 {
        return Ok(whole.to_string());
    }
    let digits = format!("{frac:0width$}", width = usize::from(decimals));
    Ok(format!("{whole}.{}", digits.trim_end_matches('0')))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unit_follows_decimals() {
        assert_eq!(value_unit(9), Ok(1_000_000));
        assert_eq!(value_unit(6), Ok(1_000));
        assert_eq!(value_unit(3), Ok(1));
        assert_eq!(value_unit(4), Ok(10));
        assert_eq!(value_unit(0), Ok(1));
        assert_eq!(value_unit(19), Err(Error::InvalidValue));
    }

    #[test]
    fn conversions_round_trip_and_reject_non_multiples() {
        for decimals in [3u8, 6, 9, 13] {
            for value in [1u32, 250, VALUE_LIMIT - 1] {
                let base = value_to_base_units(value, decimals).unwrap();
                assert_eq!(base_units_to_value(base, decimals), Ok(value));
            }
        }
        // 1 SOL is 1,000 units; 2^30 - 1 units is 1,073,741.823 SOL
        assert_eq!(base_units_to_value(1_000_000_000, 9), Ok(1_000));
        assert_eq!(base_units_to_value(1_000_001, 9), Err(Error::InvalidValue));
        assert_eq!(base_units_to_value(0, 9), Err(Error::InvalidValue));
        assert_eq!(base_units_to_value(u64::from(VALUE_LIMIT) * 1_000_000, 9), Err(Error::InvalidValue));
        assert_eq!(base_units_to_value((u64::from(VALUE_LIMIT) - 1) * 1_000_000, 9), Ok(VALUE_LIMIT - 1));
        // 1 USDC is 1,000 units; 0.0005 USDC (500 base units) is not a whole unit
        assert_eq!(base_units_to_value(1_000_000, 6), Ok(1_000));
        assert_eq!(base_units_to_value(500, 6), Err(Error::InvalidValue));
        // the largest note overflows u64 above 13 decimals
        assert!(value_to_base_units(VALUE_LIMIT - 1, 13).is_ok());
        assert_eq!(value_to_base_units(VALUE_LIMIT - 1, 14), Err(Error::InvalidValue));
        assert_eq!(value_to_base_units(VALUE_LIMIT - 1, 18), Err(Error::InvalidValue));
    }

    #[test]
    fn token_amount_is_shown_as_value_times_unit() {
        assert_eq!(format_token_amount(1_000, 9).unwrap(), "1");
        assert_eq!(format_token_amount(1, 9).unwrap(), "0.001");
        assert_eq!(format_token_amount(1_500, 9).unwrap(), "1.5");
        assert_eq!(format_token_amount(VALUE_LIMIT - 1, 9).unwrap(), "1073741.823");
        assert_eq!(format_token_amount(VALUE_LIMIT - 1, 6).unwrap(), "1073741.823");
        assert_eq!(format_token_amount(250, 6).unwrap(), "0.25");
        assert_eq!(format_token_amount(7, 0).unwrap(), "7");
    }
}
