# FrequencyLoopNoGo.lean

- Quelle: [eigen/ssz-verwandt/uhren-frequenz/2bc6f84b97c2/FrequencyLoopNoGo.lean](../../eigen/ssz-verwandt/uhren-frequenz/2bc6f84b97c2/FrequencyLoopNoGo.lean)
- Herkunft im Arbeitsbestand: `physics/math-revision.TiPD2jlh/freq/FrequencyLoopNoGo.lean`; Zuordnung: SSZ-Bezug: uhren-frequenz.
- SHA-256: `2bc6f84b97c2ce9eccd4a9f8cb072e86a6f1cdafb54304272a5b1a4007009c28`; Arbeitsstand (mtime, UTC): `2026-11-24T13:33:22.195644+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `FrequencyLoopNoGo`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 4 Theorem-Einträge | [`FrequencyLoopNoGo`](../../eigen/ssz-verwandt/uhren-frequenz/2bc6f84b97c2/FrequencyLoopNoGo.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Verwandt__FrequencyLoopNoGo.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Verwandt__FrequencyLoopNoGo.json) |
| SSZ-verwandter Quellreplay | `SSZ_BUILD_WITH_QUERIES`; 3 Axiomabfragen | [`FrequencyLoopNoGo`](../../eigen/ssz-verwandt/uhren-frequenz/2bc6f84b97c2/FrequencyLoopNoGo.lean) | [Quittung](../../evidence/ssz-verwandt/receipt.json) · [Rohlog](../../evidence/ssz-verwandt/FrequencyLoopNoGo.log) |

Benannte transitive Axiome im Replay der SSZ-verwandten Quellen (kein Ersatz für die Signaturprüfung):

- `FrequencyLoopNoGo.closed_chain`: `propext`, `Classical.choice`, `Quot.sound`.
- `FrequencyLoopNoGo.indistinguishable`: `propext`, `Classical.choice`, `Quot.sound`.
- `FrequencyLoopNoGo.open_chain`: `propext`, `Classical.choice`, `Quot.sound`.

## Fachliche Einordnung

Die Logarithmensumme positiver benachbarter Frequenzquotienten wird zu einer Differenz der Endfrequenzen; ein geschlossener Vergleich mit identischem Endwert ist exakt null. Ohne gemeinsame Zwischenereignisse darf diese Identität nicht auf Messdaten übertragen werden.

## Einzelaussagen

### `open_chain` · theorem

[Original, Zeile 11](../../eigen/ssz-verwandt/uhren-frequenz/2bc6f84b97c2/FrequencyLoopNoGo.lean#L11). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem open_chain (ν : ℕ → ℝ) (h : ∀ i, 0 < ν i) (n : ℕ) :
    loop ν n = Real.log (ν 0) - Real.log (ν n)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `closed_chain` · theorem

[Original, Zeile 21](../../eigen/ssz-verwandt/uhren-frequenz/2bc6f84b97c2/FrequencyLoopNoGo.lean#L21). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem closed_chain (ν : ℕ → ℝ) (h : ∀ i, 0 < ν i) (n : ℕ) (hc : ν n = ν 0) :
    loop ν n = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `indistinguishable` · theorem

[Original, Zeile 25](../../eigen/ssz-verwandt/uhren-frequenz/2bc6f84b97c2/FrequencyLoopNoGo.lean#L25). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem indistinguishable (ν μ : ℕ → ℝ) (hν : ∀ i, 0 < ν i) (hμ : ∀ i, 0 < μ i)
    (n : ℕ) (hcν : ν n = ν 0) (hcμ : μ n = μ 0) : loop ν n = loop μ n
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
