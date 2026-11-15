/-- [aspis_pool::r2i_duplicate_plant]:
    Source: 'programs/aspis-pool/src/account_write.rs', lines 192:1-200:1 -/
def r2i_duplicate_plant := do
  let before ← account_write.invoke_for_return_data_v1 ix infos
  let value ← account_write.invoke_for_return_data_v1 ix infos
  match before with
  | none => ok value
  | some _ => ok value
