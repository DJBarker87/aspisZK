set -eu
export QUERIES=25
python3 trace25.py
LOW_CAP=1 bash signed.sh
bash low.sh
