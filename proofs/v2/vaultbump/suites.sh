#!/usr/bin/env bash
set -euo pipefail
p=$(realpath "$1")
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p evidence logs
prog=(elf/aspis_pool.so elf/aspis_r1_cost_probe_program.so elf/spl_noop.so)
bin=harness-target/release/v2_pin6
build() {
    tag=$1
    shift
    echo "7ba70e6bd8f9808e87b5da94536f6a59b9c167947ac8f48ff7554fa6aabc5a54  $p/build_harness.sh" | sha256sum -c -
    sed 's/-j 3/-j 2/;s/^set -uo/set -euo/' "$p/build_harness.sh" >host.sh
    bash host.sh "$@"
    cp logs/build_harness.time logs/"$tag".time
    cp logs/build_harness.log logs/"$tag".log
}
run() {
    tag=$1
    shift
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
      /usr/bin/time -f '%x %e %M %W' -o logs/"$tag".time "$@" >logs/"$tag".log 2>&1
    echo "$tag $(cat logs/"$tag".time)"
}
case "$2" in
standard)
    python3 -B "$here/harness.py"
    build standard v2_pin6_{negative,record_negative,probes,worst_cu}
    run probes "${bin}_probes" worst "${prog[@]}" evidence/probes.json
    run record "${bin}_record_negative" "${prog[@]}" evidence/record.json
    run negative "${bin}_negative" "${prog[0]}" "${prog[2]}" elf/bad_ret_verifier.so "${prog[1]}" evidence/negative.json cache6
    run search "${bin}_worst_cu" "${prog[@]}" evidence/search.json 1500000
    ;;
matrix)
    python3 -B "$here/matrix.py"
    build lifecycle v2_pin6_lifecycle_matrix
    for BUMP in 254 241; do
        for REG in 2 1; do
            export REG BUMP
            name="matrix-$BUMP-$REG"
            run "$name" "${bin}_lifecycle_matrix" "${prog[@]}" "evidence/$name.json" matrix-cache
            grep '^REJECT ' "logs/$name.log" >"evidence/$name.txt"
        done
    done
    ;;
sweep)
    python3 -B "$here/sweep.py" "$p"
    build sweep v2_pin6_worst_cu
    for SIZE in 400 2700; do
        for BUMP in 241 254; do
            export BUMP SIZE
            name="rollover-$BUMP-$SIZE"
            run "$name" "${bin}_worst_cu" "${prog[@]}" "evidence/$name.json" 1500000
        done
    done
    ;;
*) exit 2 ;;
esac
