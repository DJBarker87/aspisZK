fn main(){
    assert!(!cfg!(debug_assertions));
    aspis_statement::pool_v1::point_terminal::opening2_algebra_check();
    println!("2048 arbitrary E cases agree for packed path and occupancy constraints");
}
