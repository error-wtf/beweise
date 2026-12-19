# Unveränderte Vorlagen der am 10. Dezember 2026 korrigierten Forschungsdateien

Dieser Ordner enthält die Vorlagen so, wie sie vor der Korrektur vorlagen – bytegleich, als Beweis der Herkunft.
Sie sind **nicht** die geprüften Fassungen und nicht zum Kompilieren gedacht: Die Entwürfe parsten und bauten in dieser
Form gerade nicht. Die geprüften Fassungen liegen unter [`forschung/`](../../forschung/).

| Vorlage | Dateien | Herkunft |
|---|---:|---|
| `SSZ_Lean_Formalisierung_v12/lean/` | 26 | Gesamtmanuskript V1–V12, Archiv vom 9.12.2026 |
| `SSZ_V15_Back_to_the_Core/core/` | 14 | Carmen Core 0.4 / V15, Ordner vom 9.12.2026 |
| `SSZ_V16/formal/` … `SSZ_V24/formal/` | 10 | Phasenmodelle, Archive vom 9.12.2026 |
| `forschungszweig-20261208/` | 9 | Sieben RH-Module und zwei Traversal-Uhr-Module, Stand `5a600f8` vor dem strikten Lauf |
| `SSZ_V25/skelett/`, `PTATG/skelett/` | 6 | Eingefrorene Aussageskelette vom 18.12.2026 (Beweise `sorry`) in der Fassung vor der jeweiligen Korrektur; sieben Aussagen darin waren falsch und sind formal widerlegt (Nachtrag 19.12.2026; *Berichtigung 19.12.2026, 14:30 Uhr: hier stand „5“ und „fünf“*) |

Jede Datei steht mit ihrem SHA-256 in der [Herkunftsliste](../../forschung/belege/herkunft-20261210.json); das
Release-Tor prüft sie. Was gegenüber diesen Vorlagen geändert wurde – Aussage, Deklaration oder nur der Beweis –,
steht je Modul in der [Modulliste](../../forschung/module.json) und im [Register](../../forschung/REGISTER.md);
der Abgleich jeder Deklaration in [aussagen-abgleich-20261210.json](../../forschung/belege/aussagen-abgleich-20261210.json).

Anders als die übrigen Vorlagen sind die sechs Skelette unter `SSZ_V25/skelett/` und `PTATG/skelett/` keine
Entwurfsfassungen der Autoren, sondern die vor der Beweisarbeit eingefrorenen Aussagen (Kopf und `sorry`-Beweis).
Sie belegen, wie die Aussagen vor der Korrektur lauteten; die bewiesenen Fassungen liegen unter
[`forschung/ssz/phasemodelle/v25/`](../../forschung/ssz/phasemodelle/v25/README.md) und
[`forschung/riemann/ptatg/`](../../forschung/riemann/ptatg/README.md).

Nicht enthalten: Manuskripte (PDF, TeX) der Entwürfe. Die Mathverify-Vorlagen liegen unverändert im Schnappschuss
[`projekte/mathverify/`](../../projekte/mathverify/).
