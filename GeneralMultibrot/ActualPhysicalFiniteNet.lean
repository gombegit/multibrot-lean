/- A separated net on any bounded physical set from the actual
packing estimate. No compactness of the set is assumed. -/
module
public import GeneralMultibrot.ActualThickPhysicalCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_physical_finite_net {K:Set ℂ}{p:ℂ}{s r:ℝ}
    (hs:0≤s)(hr:0<r)(hK:K⊆closedBall p s):
    ∃n:ℕ,∃x:Fin n→ℂ,(∀i,x i∈K)∧
      (∀i j,i≠j → r≤dist (x i) (x j))∧
      (∀z∈K,∃i,dist z (x i)<r)∧
      (n:ℝ)*(r/3)^2≤(s+r/3)^2:=by
  have hPacking:∀n:ℕ,∀x:Fin n→ℂ,(∀i,x i∈K) →
      (∀i j,i≠j → r≤dist (x i) (x j)) → (n:ℝ)*(r/3)^2≤(s+r/3)^2:=by
    intro n x hx hsep
    exact actual_separated_center_packing hs (by positivity) x
      (fun i=>mem_closedBall.1 (hK (hx i))) (fun i j h=>by linarith [hsep i j h])
  by_contra H
  have hGrow:∀n:ℕ,∃x:Fin n→ℂ,(∀i,x i∈K)∧(∀i j,i≠j → r≤dist (x i) (x j)):=by
    intro n
    induction n with
    | zero=>
      exact ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
    | succ n ih=>
      obtain ⟨x,hx,hsep⟩:=ih
      have hNo:¬∀z∈K,∃i,dist z (x i)<r:=fun Hc=>
        H ⟨n,x,hx,hsep,Hc,hPacking n x hx hsep⟩
      push Not at hNo
      obtain ⟨z,hz,hN⟩:=hNo
      let x':Fin (n+1)→ℂ:=Fin.snoc x z
      refine ⟨x',?_,?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun i=>?_) i
        · simpa [x'] using hz
        · simpa [x'] using hx i
      · intro i j hij
        revert j
        refine Fin.lastCases ?_ (fun i=>?_) i
        · intro j
          refine Fin.lastCases ?_ (fun j=>?_) j
          · intro hh; exact (hh rfl).elim
          · intro _
            simpa [x'] using hN j
        · intro j
          refine Fin.lastCases ?_ (fun j=>?_) j
          · intro _
            simpa [x',dist_comm] using hN i
          · intro hh
            have hne:i≠j:=fun e=>hh (congrArg Fin.castSucc e)
            simpa [x'] using hsep i j hne
  obtain ⟨n,hn⟩:=exists_nat_gt ((s+r/3)^2/(r/3)^2)
  obtain ⟨x,hx,hsep⟩:=hGrow n
  exact (not_le.2 hn) ((le_div_iff₀ (sq_pos_of_pos (by positivity :0<r/3))).2
    (hPacking n x hx hsep))

end GeneralMultibrot.ActualCircleEnergySeparation
