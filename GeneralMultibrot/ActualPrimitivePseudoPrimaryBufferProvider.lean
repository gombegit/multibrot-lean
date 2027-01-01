/- Actual isolated primary-buffer part of PseudoMeasuredSource, same original namespace/fields. -/
/- Actual corrected canonical source leaf record and primary buffer.
All physical leaf positions are original holomorphic foliation, while
the corrected iterate governs only the marked finite source domains.
The final measured witness is constructed from genuine finite contacts. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoEnlargedPrimary
public import GeneralMultibrot.ActualPrimitivePseudoNarrowLowSystem
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped ENNReal Classical
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoEnlargedPrimary GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitivePseudoNarrowLowSystem
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.PrimitiveActualLowSystem
namespace GeneralMultibrot.ActualPrimitivePseudoMeasuredSource
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}(O:Outer M)(hd:2≤d)
local notation "n"=>τ*p
local notation "F₀"=>(criticalIter d c∘φ)^[n]
variable {K:Fin p→Set ℂ}
variable {q:ℕ}(e:Fin q≃M.level (τ*p))
local notation "Uₙ"=>F₀⁻¹' O.U
variable {Pₛ:Option (Fin q)→ℂ→ℂ}{hₛ:Option (Fin q)→ℝ}
variable (Hₛ:Sys (physicalDomain (((criticalIter d c∘φ)^[(τ*p)])⁻¹' O.U) (fun i:Fin q=>closure (e i).val))
    (physicalF (((criticalIter d c∘φ)^[(τ*p)])⁻¹' O.U) (fun i:Fin q=>closure (e i).val)) Pₛ hₛ)
    (Ex:EndExhaustion (U:=(((criticalIter d c∘φ)^[(τ*p)])⁻¹' O.U)) (K:=fun i:Fin q=>closure (e i).val) Pₛ hₛ)
variable (Lₛ:LowSystem Hₛ)

variable (hO:((criticalIter d c∘φ)^[(τ*p)])⁻¹'O.U⊆O.U)
    (hJ:∀i,TauCeti.IsJordanDomain (M.B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    (hSub:∀i,closure (M.B i)⊆O.U)
    (hK:∀i:ZMod p,M.K i=K (phase i))
    (hKconn:∀i,IsPreconnected (K i))(hKfull:∀i,IsPreconnected (K i)ᶜ)(hKnon:∀i,(K i).Nontrivial)
variable {y:ℕ}(Q:Fin y→ℝ→ℂ)(hQd:∀i t,DifferentiableAt ℝ (Q i) t)
    (hQsrc:∀Y:M.level (τ*p),frontier Y.val⊆⋃i,Q i '' Icc 0 1)
    (hQout:frontier (((criticalIter d c∘φ)^[τ*p]) ⁻¹' O.U)⊆⋃i,Q i '' Icc 0 1)

/-- Actual original enlarged primary disks for the one-hole
compression: every fine primary closure lies strictly inside its
own original enlarged disk, and the annulus is in the original
physical punctured plane. -/
structure PseudoPrimaryBuffer where
  B:ZMod p→Set ℂ
  openB:∀i,IsOpen (B i)
  simply:∀i,IsSimplyConnected (B i)
  bounded:∀i,IsBounded (B i)
  core:∀i,K (phase i)⊆B i
  fine:∀i,closure (M.primary n i)⊆B i
  annulus:∀i,B i\K (phase i)⊆physicalDomain O.U K
  sourceLow:∀i,∀z:physicalDomain Uₙ (fun i:Fin q=>closure (e i).val),
    z∈GeneralMultibrot.PrimitiveActualLowSystem.O Hₛ Lₛ
      (some (e.symm ((M.actualTower hd).prim n i)))→(z:ℂ)∈B i\K (phase i)

variable {M':PseudoMarked d p c φ}(O':Outer M')
variable (hOeq:O'.U=O.U)(hOldK:∀i,M.K i=M'.K i)
    (hOldB:∀i,closure (M.B i)⊆M'.B i)
variable (Cₛ:PhysicalHoles (((criticalIter d c∘φ)^[τ*p]) ⁻¹' O.U) (fun i:Fin q=>closure (e i).val))

include Cₛ Ex hO hK hOeq hOldK hOldB in
/-- The actual fine marked source low collars can all be chosen
strictly inside their own enlarged old primary annulus. This also
proves the literal source domain lies inside the original physical
punctured plane. -/
theorem actual_pseudo_primary_buffer_provider:
    ∃Lₛ':LowSystem Hₛ,Nonempty (PseudoPrimaryBuffer O hd (K:=K) e Hₛ Lₛ')∧
      physicalDomain Uₙ (fun i:Fin q=>closure (e i).val)⊆physicalDomain O.U K:=by
  let B:ZMod p→Set ℂ:=fun i=>M'.primary n i
  have hP(i:ZMod p):closure (M.primary n i)⊆B i∧IsOpen (B i)∧IsSimplyConnected (B i)∧IsBounded (B i)∧
      K (phase i)⊆B i∧B i\K (phase i)⊆physicalDomain O.U K:=by
    have hh:=actual_pseudo_enlarged_primary (τ:=τ) O' hd (by rw[hOeq];exact hO) hOldK hOldB i
    have hKset:(fun j:Fin p=>M.K (ZMod.finEquiv p j))=K:=by
      funext j
      rw [hK,phase]
      exact congrArg K ((ZMod.finEquiv p).symm_apply_apply j)
    rw [hOeq,hKset,hK i] at hh
    exact hh
  have hXY:physicalDomain Uₙ (fun i:Fin q=>closure (e i).val)⊆physicalDomain O.U K:=by
    intro z hz
    constructor
    · exact hO hz.1
    · intro hZ
      obtain ⟨j,hj⟩:=mem_iUnion.1 hZ
      let i:=ZMod.finEquiv p j
      have hi:phase i=j:=(ZMod.finEquiv p).symm_apply_apply j
      have hM:z∈M.K i:=by rw [hK,hi];exact hj
      let k:=e.symm ((M.actualTower hd).prim n i)
      have hIn:z∈closure (e k).val:=by dsimp [k];rw [e.apply_symm_apply];exact subset_closure (M.core_primary n i hM)
      exact hz.2 (mem_iUnion.2 ⟨k,hIn⟩)
  have hLow(i:ZMod p):∃ε>0,∀z∈S (hₛ (some (e.symm ((M.actualTower hd).prim n i)))),
      z.im<ε→Pₛ (some (e.symm ((M.actualTower hd).prim n i))) z∈B i:=by
    apply (Hₛ.af _).low (B i)
    apply (hP i).2.1.mem_nhdsSet.2
    change closure (e (e.symm ((M.actualTower hd).prim n i))).val⊆B i
    rw [e.apply_symm_apply]
    exact (hP i).1
  choose ε hε hL using hLow
  obtain ⟨s,hs,hS⟩:=actual_common_positive_height ε hε
  obtain ⟨L',hL'⟩:=actual_low_system_below Cₛ Hₛ Ex (fun _=>s) (fun _=>hs)
  refine ⟨L',⟨⟨B,fun i=>(hP i).2.1,fun i=>(hP i).2.2.1,fun i=>(hP i).2.2.2.1,
    fun i=>(hP i).2.2.2.2.1,fun i=>(hP i).1,fun i=>(hP i).2.2.2.2.2,?_⟩⟩,hXY⟩
  intro i z hz
  obtain ⟨v,hv,hEq⟩:=hz
  have hvS:=S_mono ((L'.half _).trans (half_le_self (Hₛ.pos _).le)) hv
  have hvE:=hv.2.trans ((hL' _).trans_le (hS i))
  exact ⟨hEq ▸ hL i v hvS hvE,fun h=> (hXY z.property).2 (mem_iUnion.2 ⟨phase i,h⟩)⟩


end GeneralMultibrot.ActualPrimitivePseudoMeasuredSource
