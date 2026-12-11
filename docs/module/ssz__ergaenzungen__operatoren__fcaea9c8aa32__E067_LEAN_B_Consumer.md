# E067_LEAN_B_Consumer.lean

- Quelle: [eigen/ssz/ergaenzungen/operatoren/fcaea9c8aa32/E067_LEAN_B_Consumer.lean](../../eigen/ssz/ergaenzungen/operatoren/fcaea9c8aa32/E067_LEAN_B_Consumer.lean)
- Herkunft im Arbeitsbestand: `physics/mathverify-closure.j159fyv5/ssz-reduction/consumer/E067_LEAN_B_Consumer.lean`; Zuordnung: SSZ-Ergänzung: operatoren.
- SHA-256: `fcaea9c8aa321c56edab8602ea944f50464f120304d06052532780a404a47637`; Arbeitsstand (mtime, UTC): `2026-11-24T10:47:02.700058+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `E067_LEAN_B_Reduction`
- Namespace-Zeilen: `E067BConsumer`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 2 Theorem-Einträge | [`E067_LEAN_B_Consumer`](../../eigen/ssz/ergaenzungen/operatoren/fcaea9c8aa32/E067_LEAN_B_Consumer.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Operatoren__E067_LEAN_B_Consumer.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Operatoren__E067_LEAN_B_Consumer.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `consumer_P22` · theorem

[Original, Zeile 20](../../eigen/ssz/ergaenzungen/operatoren/fcaea9c8aa32/E067_LEAN_B_Consumer.lean#L20). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem consumer_P22 : P22 1 2 1 1 = 0
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `consumer_luminal` · theorem

[Original, Zeile 25](../../eigen/ssz/ergaenzungen/operatoren/fcaea9c8aa32/E067_LEAN_B_Consumer.lean#L25). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem consumer_luminal :
    (Matrix.diagonal ![1, 2, 3] : Matrix (Fin 3) (Fin 3) ℝ)⁻¹
      * ((4:ℝ) • (Matrix.diagonal ![1, 2, 3]))
      = (4:ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
