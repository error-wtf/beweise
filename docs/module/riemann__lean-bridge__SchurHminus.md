# SchurHminus.lean

- Quelle: [eigen/riemann/lean-bridge/SchurHminus.lean](../../eigen/riemann/lean-bridge/SchurHminus.lean)
- Herkunft im Arbeitsbestand: `physics/clones/Riemann-Zeta-Zero-Finding-Suite/docs/LEAN_BRIDGE/SchurHminus.lean`; Zuordnung: RH: Brücke zum Forschungsrepo.
- SHA-256: `849ad429bcd29e877bac988add05644e8b7a074a68f18bcdc92c24121bf96407`; Arbeitsstand (mtime, UTC): `2026-11-23T18:08:10+00:00`.
- Git-Metadaten für die exakten Bytes: `74e534c1e961f52ccd20b04bb618979972289c45`; `root` am `2026-11-23T19:08:10+01:00`.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.
- [Quellblob am identischen Git-Commit](https://github.com/error-wtf/Riemann-Zeta-Zero-Finding-Suite/blob/74e534c1e961f52ccd20b04bb618979972289c45/docs/LEAN_BRIDGE/SchurHminus.lean)

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 8 Theorem-Einträge | [`Mathverify.SchurHminus`](../../projekte/mathverify/Mathverify/SchurHminus.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/Mathverify__Mathverify_SchurHminus.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/Mathverify__Mathverify_SchurHminus.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 8 Theorem-Einträge | [`Mathverify.SchurHminus`](../../projekte/mathverify/Mathverify/SchurHminus.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SchurHminus.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.SchurHminus.json) |

## Fachliche Einordnung

Historischer Ausdruck für das Schur-Komplement unter lokalen Normierungen. Nicht mit dem T−4β-Ausdruck der späteren vollständigen komplexen Rechnung gleichsetzen, bevor Definitionen abgeglichen sind.

## Einzelaussagen

### `schur_Hminus` · theorem

[Original, Zeile 23](../../eigen/riemann/lean-bridge/SchurHminus.lean#L23). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem schur_Hminus {q β P T kk kk' H11 H12 H21 H22 : ℝ}
    (hβ : 0 < β) (hP : 0 < P) (hq : q ≠ 0)
    (h11 : H11 = 2 * β * q)
    (hprod : H12 * H21 = q * q * kk * kk)
    (h22 : H22 = q * ((T - 2 * β) * (1 + kk) + kk') / P) :
    H22 - H12 * H21 / H11
      = q * ((T - 2 * β) * (1 + kk) + kk' - P * kk ^ 2 / (2 * β)) / P
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
