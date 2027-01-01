/- Source-only. Finite-horizon coherent marked generation equality
from the literal retained old target positive contours. The proof
does not posit charts or buffer bounds beyond the actual finite
prepared horizon, nor assume the desired generation identities. -/
module
public import GeneralMultibrot.ActualPrimitiveAllAdjacentLabels
public import GeneralMultibrot.ActualPrimitiveNewPositiveBoundaryTransfer
public import GeneralMultibrot.ActualPrimitiveSemiClosedCollar
@[expose] public section
noncomputable section
open Set Metric Topology Function
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveCoherentMarkTower
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveMarkedTowerEndInput
open GeneralMultibrot.ActualPrimitiveOldLevelRetention
open GeneralMultibrot.ActualPrimitiveAllAdjacentLabels
open GeneralMultibrot.ActualPrimitiveNewPositiveBoundaryTransfer
open GeneralMultibrot.ActualPrimitiveSemiClosedCollar
namespace GeneralMultibrot.ActualPrimitiveFiniteGenerationFromContours
variable {d N q:ℕ}{F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (T:Tower d F G Kᶜ Lᶜ)(M:MarkedParts F G K L P Q)
variable (hMatch:∀t z,z∈lev F K t→M.h t z=GeneralMultibrot.ActualPrimitiveCoherentRootStep.extend (T.H t) z)
variable (hCount:∀t≤N,2≤(P.P t).n)
variable (E:∀t≤N,Fin (P.P t).n→ℂ≃ₜℂ)
variable (hE:∀t(ht:t≤N)i,(P.P t).E i=disk (E t ht) i)
variable (B:∀t≤N,Fin (P.P t).n→ℝ)
variable (hB:∀t(ht:t≤N)i,1<B t ht i)(hDD:∀t(ht:t≤N),Pairwise (Disjoint on broad (E t ht) (B t ht)))
variable (X W:Fin q→Set ℂ)
variable (hX:∀i,(X i).Nonempty)(hXD:Pairwise (Disjoint on X))
variable (lab:∀t≤N,Fin (Q.P t).n→Fin q)
variable (hLab:∀t(ht:t≤N)i,X (lab t ht i)=(Q.P t).E i)
variable (hW:∀i,X i⊆W i)(hJ:∀i,TauCeti.IsJordanDomain (W i))
variable (hWD:Pairwise (Disjoint on fun i=>closure (W i)))
variable (hBuffer:∀t(ht:t≤N)i,MapsTo (M.k t)
  (closure (W (lab t ht i))\(Q.P t).E i)
  (E t ht ((M.e t).symm i) ''ball 0 (B t ht ((M.e t).symm i))))

include hMatch hCount hE hB hDD hX hXD hLab hW hJ hWD hBuffer in
theorem actual_adjacent_generation_of_contours(n:ℕ)(hn:n+1≤N)(j:Fin (Q.P n).n):
    fineLabel M n j=P.old n (oldLabel M n j):=by
  let hn0:n≤N:=Nat.le_of_succ_le hn
  let V:=W ∘ lab n hn0
  have hC(i:Fin (Q.P n).n):Nonempty (Collar (V i) ((Q.P n).E i)):=by
    apply actual_semiclosed_collar (hJ _) ((Q.P n).compact i) ((Q.P n).connected i)
      ((Q.P n).full i) ((Q.P n).nontriv i)
    exact hLab n hn0 i ▸ hW (lab n hn0 i)
  let C:=fun i=>(hC i).some
  have hV:∀i,V i\(Q.P n).E i⊆lev G L (n+1):=by
    intro i z hz
    exact (actual_retained_collar_transfer M n 1 X W hX hXD (lab n hn0) (lab (n+1) hn)
      (hLab n hn0) (hLab (n+1) hn) hW hWD (E (n+1) hn) (B (n+1) hn)
      (hBuffer (n+1) hn) i ⟨subset_closure hz.1,hz.2⟩).1
  exact actual_all_adjacent_labels T M hMatch n (hCount n hn0) (E n hn0) (E (n+1) hn)
    (hE n hn0) (hE (n+1) hn) (B n hn0) (hB n hn0) (hDD n hn0) V C hV j

include hMatch hCount hE hB hDD hX hXD hLab hW hJ hWD hBuffer in
theorem actual_finite_generation_of_contours(n m:ℕ)(hn:n+m≤N)(j:Fin (Q.P n).n):
    (M.e (n+m)).symm (olderAt Q n m j)=olderAt P n m ((M.e n).symm j):=by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hnm:n+m≤N:=by omega
    change (M.e (n+m+1)).symm (Q.old (n+m) (olderAt Q n m j))=
      P.old (n+m) (olderAt P n m ((M.e n).symm j))
    have he:=actual_adjacent_generation_of_contours T M hMatch hCount E hE B hB hDD X W hX hXD
      lab hLab hW hJ hWD hBuffer (n+m) hn (olderAt Q n m j)
    change (M.e (n+m+1)).symm (Q.old (n+m) (olderAt Q n m j))=
      P.old (n+m) ((M.e (n+m)).symm (olderAt Q n m j)) at he
    rw [he, ih hnm]
end GeneralMultibrot.ActualPrimitiveFiniteGenerationFromContours
