# Register der Forschungsmodule (Forschungszweig)

Generiert aus der Nanoda-Quittung [belege/nanoda.json](belege/nanoda.json) und der Modulliste in [replay.py](replay.py) durch `tools/build_research_register.py`; `--check` läuft im Release-Tor (`tools/check_release.py`) und vergleicht Quellhashes, Modullisten und die Zählung in [PRUEFSTAND.md](PRUEFSTAND.md) gegen diese Seite. Keine handgeschriebene Einordnung.

Stand der Quittung: 26 Module, 144 exportierte Deklarationen. Axiome: nur `propext`, `Classical.choice`, `Quot.sound` (Nanoda-Konfiguration der Quittung, `unpermitted_axiom_hard_error`). Die Hashes sind die der replizierten Dateien. Fachliche Einordnung, Grenzen und Korrekturen: [PRUEFSTAND.md](PRUEFSTAND.md) und [belege/kontrollen.txt](belege/kontrollen.txt).

| Linie | Modul | Quelle | Deklarationen | SHA-256 der Quelle |
|---|---|---|---:|---|
| RH | `EulerTransfer` | `riemann/prim-inversion/EulerTransfer.lean` | 2 | `9d82fb844eeb9a96739cf067763a11e3bfe2d3585743a8658e045cb95158d4ea` |
| RH | `Exclusion` | `riemann/prim-inversion/Exclusion.lean` | 4 | `90c65ae2acbda1f47c55b1530245ba2bb21265d3b44ff8cf1415e2dc88bdaf35` |
| RH | `GcdRearrange` | `riemann/prim-inversion/GcdRearrange.lean` | 7 | `63b599f69109c89ddb66281991214361eb1ea9f2eba0309115d0167b947e23a6` |
| RH | `GcdSplit` | `riemann/prim-inversion/GcdSplit.lean` | 4 | `734dcfdd7fad702ae614e3561120fd4ebc9debbcb063932477fabcd2f6aae56a` |
| RH | `MuMuCoefficients` | `riemann/prim-inversion/MuMuCoefficients.lean` | 7 | `d3a99d407470b1e4adf4cc21721ef96987fb17da747357d226acac7c876a78b7` |
| RH | `Multilinear` | `riemann/prim-inversion/Multilinear.lean` | 2 | `a6c9681af55079f4ca4383393b8921c4bcd770e70752392d72c759ffc79dbca6` |
| RH | `ParityIndicator` | `riemann/prim-inversion/ParityIndicator.lean` | 5 | `e1ad03afbbadbb6ba4a5de27a83c1dda974b26bbc7bf8a775566f76c95cdb4a9` |
| RH | `PrimeCoefficient` | `riemann/prim-inversion/PrimeCoefficient.lean` | 2 | `2c35dc878d2176dec41a1e9d299906e60fea83a58dc91dfdbede5903bd22a319` |
| RH | `Rectangle` | `riemann/prim-inversion/Rectangle.lean` | 2 | `4683c452c503c371f656ef8e0fea828dd27059e186d9b7a289cf8ef9af6c739d` |
| RH | `ResidualFactor` | `riemann/prim-inversion/ResidualFactor.lean` | 10 | `8fe5b41983fc73a099763235a4057650a20492d32930a845683cf230dd501fad` |
| RH | `SquarefreeSupport` | `riemann/prim-inversion/SquarefreeSupport.lean` | 5 | `b919e4d2b6b75067b6be5093b48542c54da084103878ddc564c19ee4d82161c7` |
| RH | `Transport` | `riemann/prim-inversion/Transport.lean` | 1 | `fec91aad5bc3edbd8bd5a487538522164f5a52e9efca2231637dc3f565dee7dd` |
| RH | `VaughanIdentity` | `riemann/prim-inversion/VaughanIdentity.lean` | 5 | `ebca737f036b35f275592041b75439dad135e0b93c0bee872c6468fc9ad944a9` |
| SSZ | `BandLimit` | `ssz/traversal-uhr/BandLimit.lean` | 1 | `7c0c6cc815dfa981871223bcc42e8a2459e0b271bf2b3be3557a51e44f6add35` |
| SSZ | `ComovingPhaseAndSymmetry` | `ssz/traversal-uhr/ComovingPhaseAndSymmetry.lean` | 10 | `64ae47a1010a9e070e694d025576dff5fc82e9989f95167aa7b7f8656c01848c` |
| SSZ | `FiniteTraversalClock` | `ssz/traversal-uhr/FiniteTraversalClock.lean` | 15 | `87adf9d805bb7529398b7885d859267190e393447cb2a925dd037d98e0bae20d` |
| SSZ | `FirstOrderCone` | `ssz/traversal-uhr/FirstOrderCone.lean` | 9 | `9ea13a67e13a41360c65f11005e0c0211e27a6d97a98f297ea4e74a32f18ae6f` |
| SSZ | `FourierCoin` | `ssz/traversal-uhr/FourierCoin.lean` | 3 | `a4d712bbe5bb74424ed54e20227c40dd948f3014c9b3b92740e0378b3095579b` |
| SSZ | `InnerOuterSegmentation` | `ssz/traversal-uhr/InnerOuterSegmentation.lean` | 7 | `fb4825bc7ccc92117e6ce0e30d4ec6f44903aa5ac8dac2442af7735e3ec730c7` |
| SSZ | `MixedStateClock` | `ssz/traversal-uhr/MixedStateClock.lean` | 6 | `5ddec1570919be89fee2f01249887a95d4c38498d9a79b52c773cbd88af89361` |
| SSZ | `MovingSource` | `ssz/traversal-uhr/MovingSource.lean` | 2 | `2d5705ef1b7589ca41cdf07a952976fee2aeaa47dca647e3744e53f7f6a00957` |
| SSZ | `SagnacFactorization` | `ssz/traversal-uhr/SagnacFactorization.lean` | 8 | `94a46ae320a4749f86134c8e1cf12c6a872f3cd9f473e98a5a572c0adf1f6931` |
| SSZ | `SecondOrderCone` | `ssz/traversal-uhr/SecondOrderCone.lean` | 7 | `02e97584fb3bb817b3e6d61ac1ebda293dcb145da24ccea4694f47b68f62c6fa` |
| SSZ | `SegmentationInertia` | `ssz/traversal-uhr/SegmentationInertia.lean` | 9 | `f3df1cbcd201c2d024867b88b66c199103273568a250da2bda082029e43dd7cf` |
| SSZ | `TraversalClock` | `ssz/traversal-uhr/TraversalClock.lean` | 4 | `82309529f8d0d2933601e9de8df94e590ba3cf7f821d06540be51725bf0dda8f` |
| SSZ | `TwoComponentTransfer` | `ssz/traversal-uhr/TwoComponentTransfer.lean` | 7 | `57c063b9ab50383bdd2a4423f8c3ae9ab6e60a037a1d7814ef3febe965b9ad3f` |
