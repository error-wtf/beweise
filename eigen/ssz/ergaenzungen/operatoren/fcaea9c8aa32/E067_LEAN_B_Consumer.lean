/-
CONSUMER für E067_LEAN_B_Reduction v2 (mathverify-closure.j159fyv5/ssz-reduction).
Elaboriert gegen das FRISCHE v2-Olean; LEAN_PATH enthält NUR den
ssz-reduction-Buildordner + die gepinnten Lake-Paketbibliotheken aus
/home/error/math-verify (Eigenbuild von math-verify ist bewusst NICHT im Pfad —
Unabhängigkeitstest).
Prüft: Modul lädt unter der Pin, beide Sätze sind auf Instanzen ANWENDBAR,
Axiomlisten der Sätze und der Consumer-Theoreme sind ohne sorryAx.
Instanzen sind reine Algebra — KEINE Physikaussage, keine Wirkungsableitung.
-/

import E067_LEAN_B_Reduction

namespace E067BConsumer

open E067LeanB

/-- C1: P22_vanishes anwendbar auf konkreten rationalen Slot-Werten
(a3=1, a4=2, f=1, ℓ=1). Reine Algebra, keine Physikaussage. -/
theorem consumer_P22 : P22 1 2 1 1 = 0 :=
  P22_vanishes 1 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- C2: luminal_instance anwendbar an K = diag(1,2,3), fh = 4.
Reine Algebra; die Instanz WAHLT K — sie leitet G = fh•K nicht her. -/
theorem consumer_luminal :
    (Matrix.diagonal ![1, 2, 3] : Matrix (Fin 3) (Fin 3) ℝ)⁻¹
      * ((4:ℝ) • (Matrix.diagonal ![1, 2, 3]))
      = (4:ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine luminal_instance _ _ ?_
  norm_num [Matrix.det_diagonal, Fin.prod_univ_three]

#print axioms E067LeanB.P22_vanishes
#print axioms E067LeanB.luminal_instance
#print axioms E067BConsumer.consumer_P22
#print axioms E067BConsumer.consumer_luminal
