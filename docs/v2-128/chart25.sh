set -eu
export QUERIES=25
python3 chart25.py
sed 's/let mut seed=1u8;/let mut seed=2u8;/' unsigned.orig > seed2.orig
sed "s/unsigned.orig/seed2.orig/" signed.py > signed2.py
sed 's/python3 signed.py/python3 signed2.py/' signed.sh > signed2.sh
LOW_CAP=1 bash signed2.sh
mkdir -p holdout
sed 's|full$QUERIES/|holdout/|;s/f="low-/f="holdout-/' low.sh > holdout.sh
bash holdout.sh
