# E067P5ActionBlock.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/E067P5ActionBlock.lean](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/E067P5ActionBlock.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/E067P5ActionBlock.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `b7fe6e7ed8853495cdcf78565204363974c37e7479e9d5957efc617886e4184c`; Arbeitsstand (mtime, UTC): `2026-11-24T09:58:01+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `MasonSingular`, `Mathlib.Tactic`
- Namespace-Zeilen: `E067P5ActionBlock`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 12 Theorem-Einträge | [`E067P5ActionBlock`](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/E067P5ActionBlock.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-NachtragMason__E067P5ActionBlock.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-NachtragMason__E067P5ActionBlock.json) |

## Fachliche Einordnung

Bindet die expliziten endlichen P5-Blockgleichungen an Stationarität und Eindeutigkeit unter den angenommenen Bedingungen. Nicht das ganze Wirkungsmodell und keine Gültigkeit an singulären Punkten.

## Einzelaussagen

### `stationary_iff` · theorem

[Original, Zeile 25](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/E067P5ActionBlock.lean#L25). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem stationary_iff (L b1 v10 v11 v1 v6 vDot hDot j H1 A1 : ℝ) (hL : L ≠ 0) :
    e1 L b1 v11 j H1 A1 = 0 ∧ e2 L v10 v11 v1 v6 vDot hDot H1 A1 = 0 ↔
      equations b1 v11 v10 (-j/L) (-(2*v1/L)*vDot + (v6/2)*hDot) H1 A1
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `unique_stationary` · theorem

[Original, Zeile 40](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/E067P5ActionBlock.lean#L40). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem unique_stationary (L b1 v10 v11 v1 v6 vDot hDot j : ℝ)
    (hL : L ≠ 0) (hd : delta b1 v11 v10 ≠ 0) :
    ∃! x : ℝ × ℝ, e1 L b1 v11 j x.1 x.2 = 0 ∧
      e2 L v10 v11 v1 v6 vDot hDot x.1 x.2 = 0
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `neutral_stationary_iff` · theorem

[Original, Zeile 48](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/E067P5ActionBlock.lean#L48). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem neutral_stationary_iff (L b1 v10 v1 vDot j H1 A1 : ℝ)
    (hL : L ≠ 0) (hb : b1 ≠ 0) (hw : v10 ≠ 0) :
    e1 L b1 0 j H1 A1 = 0 ∧ e2 L v10 0 v1 0 vDot 0 H1 A1 = 0 ↔
      H1 = -j/(L*(2*b1)) ∧ A1 = -(v1*vDot)/(L*v10)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
