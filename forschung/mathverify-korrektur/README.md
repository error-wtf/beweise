# Mathverify – Korrektur-Overlay (Nachtrag vom 10. Dezember 2026)

[projekte/mathverify](../../projekte/mathverify/) ist ein bytegenauer Schnappschuss des Projekts `math-verify`
und bleibt unverändert (er ist an seinen historischen Lauf vom 3. Dezember 2026 gebunden, siehe
[docs/MATHVERIFY.md](../../docs/MATHVERIFY.md)). Dieser Ordner enthält korrigierte Fassungen von acht Dateien.
Der Replay legt sie über den Schnappschuss: In [module.json](../module.json) steht diese Quelle nach dem
Schnappschuss, spätere Quellen überschreiben frühere. Alles andere kommt bytegleich aus dem Schnappschuss.

Erstmals strikt kompiliert (`-DwarningAsError=true`), vollständig diagnostiziert und mit Nanoda nachgerechnet:
[Satzregister](../SATZREGISTER.md), Modultafel mit Quellhashes: [Register](../REGISTER.md), Lauf und Grenzen:
[Prüfstand](../PRUEFSTAND.md). Hashes der Originalfassungen: [herkunft-20261210.json](../belege/herkunft-20261210.json).

| Datei | Art | Korrektur |
|---|---|---|
| `SszItem9Unterbestimmung.lean` | **Aussage** | Siehe unten. |
| `E067RH_Volterra.lean` | Deklaration, Beweis | `uMinus`, `uPlus`: Binder `θ` → `_θ` (im Rumpf unbenutzt, Linter `unusedVariables`; Typ alpha-äquivalent). Im Beweis `hPhase.comp_ofReal`. |
| `SpectralDiagnostics.lean` | Deklaration, Beweis | `neff_two_mode_bound`: Binder `_hr` → `hr` (alpha-äquivalent). `ipr_lower_bound`: Referenzen auf `ha`, `hb`, `hr`. |
| `Probe.lean` | Sonde | `#check (Complex.conj)` → `#check (star)` bei `open scoped ComplexConjugate`; `Complex.conj` gibt es in dieser Mathlib-Fassung nicht mehr. |
| `E067B2A3Derivative.lean` | Beweis | Überzählige `ring`- und `simp only []`-Schritte, `rw`-Richtung in `deriv_forms_consistent`, Zwischenschritte für negative Terme. |
| `E067_LEAN_B_Reduction.lean` | Beweis | Nenner-Beweis in `P22_vanishes`, `Matrix.nonsing_inv_mul` mit `isUnit_iff_ne_zero.mpr hK`. |
| `LyapunovEntries.lean` | Beweis | `have _hJ := hJ` (unbenutzte Hypothese). |
| `Sylvester3x3.lean` | Beweis | `push_neg` → `push Not`. |

## Item 9: eine falsche Aussage und ihr Ersatz

Die Entwurfsfassung enthielt drei Fehler im Zusatzblock zum Gradientenzweig `p = 3`:

1. `sol_p3` hatte den Exponenten `^ (1/2)` ohne Typangabe. In Lean ist `1/2` damit die Natürliche-Division,
   also `0`: Die Funktion wäre konstant `0` gewesen.
2. Der Satz `sol_p3_satisfies` behauptete, die Kandidatenfunktion löse
   `dΞ/dr = −(M/r²)(1+Ξ)³`. Das stimmt nicht. Richtig ist die Gleichung mit der Viertel-Masse `M/4`.
3. Der "Beweis" bestand aus einem `sorry`.

Ein Build-Ergebnis dieser Datei lag nie vor: Im Projektbaum gibt es kein `.olean` dafür, und der historische Lauf
vom 3. Dezember scheiterte mit Elaborationsfehlern ab Zeile 92. Der Dateikopf behauptete gleichwohl „Kein `sorry`“
und „… maschinengeprüft. Kein `sorry` im File.“ Die Korrektur:

- `sol_p3_satisfies_quarter_mass`: unter `r ≠ 0`, `M/r + C ≠ 0`, `−2/(M/r + C) > 0` gilt
  `deriv (fun x => sol_p3 M C x) r = −(M/(4r²)) · (1 + sol_p3 M C r)³`.
- `sol_p3_original_claim_is_false`: `¬ ∀ M C r, r ≠ 0 → −2/(M/r + C) > 0 → sszt_eq 3 M (fun x => sol_p3 M C x) r`
  (Gegenbeispiel `M = 1`, `C = −5`, `r = 1`).

Die drei Kernsätze der Datei (Entkopplung, Gegenbeispiel der linearen Kopplung, β-Familie) sind unverändert.
`sol_p3_initial` trägt denselben Exponenten und bezieht sich jetzt auf die korrigierte Funktion. Der Nachtrag im Dateikopf beschreibt die Korrektur; `#print axioms` deckt alle fünf Sätze ab.

## Was das nicht ist

Keine Änderung am Projekt `math-verify` selbst und keine Rückübertragung: Dort liegen weiterhin die alten
Dateien. Die Korrekturen sind ein Nachtrag im Repo; ob sie ins Projekt übernommen werden, entscheidet die
Projektseite.
