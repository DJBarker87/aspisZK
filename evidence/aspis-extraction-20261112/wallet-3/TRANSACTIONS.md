# Local transaction hashes

Status: target not yet established.

| Operation | Signature | Signed bytes SHA-256 | Slot |
| --- | --- | --- | ---: |
| keeper-0-255 | `5FReVFM6PDTXV4K9SFnPGBie3PTJXeh6Utv8PXT7xbNpFVMyBiv5MBYuj5Kew1QmWJ2VZKAQCaQybNR8abZc5nNX` | `dff3683cf83de41a61ebdd9da54757671e54ae4b5ecfe4a947c660e215a14aee` | 10774 |
| deposit | `5iPpAAbjEGudJvifEdZ5wo31Cc7b3C3E6TConef4i73MxSoL9KfJcEqLKrBmopt9rEYZFv8ojQQcUuZEmmgFQoMt` | `b1efb49fd45e4a695c708440e8c34f60589167523bb0a2bcc71a99f59f6c03fa` | 531 |
| terminal-rejected | `5WsvCH48pAUk5BoRpKwJUM3qrPqbpzQpQY1SkmWeCZ4PeTaBMvCi2t9LZdXubvqU1VjzrCvj6xmpE9oshrgvdEMR` | `063f6154ce87d4e28f6f8b9ce6453c8450b202245eda361452b471016ad094d5` | 13409 |
| terminal-success | `qUT9oTYE9sxPiwKPs7EqmJY9Zfuw1UKqGkNorG5Bc8eiCqBsWPaaY2MpB5ZxWKbiGEkcyeme2kTqRc8NLqJYbYE` | `92fc497f64331718f501cd9c0b10f9eb906347675b8ccb651cf0797775273a32` | 15376 |
| terminal-success | `2GqhmqHgPnJxc9ns42cGDFnFwSBCtfyPfRWV8nGcVPzhHs6cfG2uPa7jrt1DDGwKeMjPzuUy3LicVfQQkBggBoF4` | `4743b52fdca0d856dc1b4d0b4a91f0d4dedc72d229b5d042c66deccbf822367b` | 17484 |

All finalized metadata and public signed bytes are in public/. Refund signatures and zero-balance transitions are in public/refund-summary.json. The local04 rollover was simulated and unsent, retained separately under failure-04/.
