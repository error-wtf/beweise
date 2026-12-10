# P0NoGo.lean

- Quelle: [eigen/riemann/lean-bridge/P0NoGo.lean](../../eigen/riemann/lean-bridge/P0NoGo.lean)
- Herkunft im Arbeitsbestand: `physics/clones/Riemann-Zeta-Zero-Finding-Suite/docs/LEAN_BRIDGE/P0NoGo.lean`; Zuordnung: RH: Brücke zum Forschungsrepo.
- SHA-256: `fa2b1cfd94d1070f5b1ab4f19c324e5dee64d35516367ef07eeae066ffc61751`; Arbeitsstand (mtime, UTC): `2026-11-23T13:59:01+00:00`.
- Git-Metadaten für die exakten Bytes: `7855e2da9832ad62e7fc97b19a76ba3bc0cd8faa`; `root` am `2026-11-23T15:00:39+01:00`.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.
- [Quellblob am identischen Git-Commit](https://github.com/error-wtf/Riemann-Zeta-Zero-Finding-Suite/blob/7855e2da9832ad62e7fc97b19a76ba3bc0cd8faa/docs/LEAN_BRIDGE/P0NoGo.lean)

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 3 Theorem-Einträge | [`Mathverify.P0NoGo`](../../projekte/mathverify/Mathverify/P0NoGo.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/Mathverify__Mathverify_P0NoGo.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/Mathverify__Mathverify_P0NoGo.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 3 Theorem-Einträge | [`Mathverify.P0NoGo`](../../projekte/mathverify/Mathverify/P0NoGo.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.P0NoGo.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.P0NoGo.json) |

## Fachliche Einordnung

Ein Gegenfall bzw. Ausschlusslemma unter expliziten Maß- und Nichtnullbedingungen. Der mathematische Gegenfall widerlegt die formulierte Aussage unter diesen Annahmen, nicht pauschal jede verwandte physikalische Theorie.

## Einzelaussagen

### `no_go_core` · theorem

[Original, Zeile 24](../../eigen/riemann/lean-bridge/P0NoGo.lean#L24). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem no_go_core {q f : ℝ → ℝ} (hq : Continuous q) (hqn : ∀ x, 0 ≤ q x)
    (hf : Continuous f) (hfne : ∀ᵐ x : ℝ, f x ≠ 0)
    (hI : Integrable (fun x => q x * (f x) ^ 2) volume)
    (hzero : ∫ x : ℝ, q x * (f x) ^ 2 = 0) : q = 0
```

Im Beweisskript sichtbar: `filter_upwards` (kombiniert eventuale Aussagen im selben Filter); `exact` (übergibt einen expliziten Beweisterm); `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
