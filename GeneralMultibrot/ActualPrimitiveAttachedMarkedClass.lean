/- True proper-class transport from raw thin source to canonical
original attachments and their marked universal lifts. The trim map
is any actual homeomorphism, including the local physical trim of
arbitrary reused top inverse contours. No global level equation. -/
module
public import GeneralMultibrot.ActualPrimitiveAttachedMiddleLift
public import GeneralMultibrot.ActualPrimitiveRawRadiusMonotone
public import GeneralMultibrot.ActualPrimitiveDetouredTowerClass
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveActualLowCoverLift
open GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitiveRawReversal
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass (phom_map_homeo)
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery (Y)
namespace GeneralMultibrot.ActualPrimitiveAttachedMarkedClass
set_option maxHeartbeats 3500000
variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
variable (D:PhysicalHoles U K){P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
include D H Ex in
theorem actual_original_low_below (b:Option (Fin p)→ℝ)(hb:∀i,0<b i):
    ∃L:LowSystem H,∀i,L.k i<b i:=by
  choose k hk hkhalf hkl using fun e=>exists_low_lift (H.af e) D.openDomain
  let k':Option (Fin p)→ℝ:=fun i=>min (k i) (b i)/2
  have hk' i:0<k' i:=half_pos (lt_min (hk i) (hb i))
  have hk'k i:k' i≤k i:=(half_lt_self (lt_min (hk i) (hb i))).le.trans (min_le_left _ _)
  have hk'h i:k' i≤h i/2:=(hk'k i).trans (hkhalf i)
  refine ⟨⟨k',hk',hk'h,fun i=>(hkl i (k' i) (hk' i) (hk'k i)).1,
    fun i=>(hkl i (k' i) (hk' i) (hk'k i)).2,
    actual_compact_individual D H Ex k' hk' (fun e=>(hk'h e).trans (half_le_self (H.pos e).le))⟩,?_⟩
  exact fun i=>(half_lt_self (lt_min (hk i) (hb i))).trans_le (min_le_right _ _)
variable (L:LowSystem H)
include D H Ex L in
theorem actual_original_proper_class_marked (a:Arc P h)(A:MarkedPath (Y:=physicalDomain U K) a)
    (f:J→physicalDomain U K)(hF:PHom A.path f):
    ∃B:MarkedPath (Y:=physicalDomain U K) a,B.path=f:=by
  obtain ⟨F,hF,hF0,hF1⟩:=hF
  obtain ⟨G,hG,hGP,hG0,_,_⟩:=marked_homotopy_lift H L D.openDomain A hF hF0
  let t₀:J:=⟨1/2,by norm_num,by norm_num⟩
  let I:=unitInterval
  letI:ContractibleSpace I:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num⟩
  letI:ContractibleSpace J:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
  let l:C(J,ℂ):=⟨fun t=>G (1,t),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hUni(ε:ℝ)(hε:0<ε):
      (∃s>0,∀t:J,(t:ℝ)<s→(l t).im<ε)∧
      ∃s>0,∀t:J,1-s<(t:ℝ)→(a.T (l t)).im<ε:=by
    obtain ⟨L',hL'⟩:=actual_original_low_below D H Ex (fun _=>ε) (fun _=>hε)
    obtain ⟨F',hFm,hFp,hF0',⟨δ,hδ,hLow⟩,⟨δ',hδ',hHigh⟩⟩:=marked_homotopy_lift H L' D.openDomain A hF hF0
    have he(q:unitInterval×J):G q=F' q:=(H.af a.e).uniq (isPreconnected_univ:IsPreconnected (univ:Set (unitInterval×J)))
      G.continuous.continuousOn F'.continuous.continuousOn
      (fun q _=>hG q.1 q.2) (fun q _=>(hGP q.1 q.2).trans (hFp q.1 q.2).symm)
      (mem_univ (0,t₀)) ((hG0 t₀).trans (hF0' t₀).symm) q trivial
    refine ⟨⟨δ,hδ,fun t ht=>?_⟩,⟨δ',hδ',fun t ht=>?_⟩⟩
    · change (G (1,t)).im<ε;rw [he];exact (hLow 1 t ht).2.trans (hL' _)
    · change (a.T (G (1,t))).im<ε;rw [he];exact (hHigh 1 t ht).2.trans (hL' _)
  exact ⟨⟨f,l,fun t=>hG 1 t,fun t=>by change P a.e (G (1,t))=(f t:ℂ);rw [hGP,hF1],
    fun ε hε=>(hUni ε hε).1,fun ε hε=>(hUni ε hε).2⟩,rfl⟩

section
variable {K' X:Set ℂ}{ι:Type*}(O:ℂ≃ₜℂ){R R':ℝ}
variable (T:↥(Y O (K:=K'))≃ₜX)(E:ι→ℂ≃ₜℂ)(B:ι→ℝ)
variable (M:↥(K'ᶜ)≃ₜext E)(hX:X⊆Y O (K:=K'))
variable {i j i' j':ι}{A₀ A₁ A'₀ A'₁:ℂ≃ₜℂ}{r₀ r₁ r'₀ r'₁:ℝ}
variable (u:RawData O R T E B M hX i j A₀ A₁ r₀ r₁)
variable (v:RawData O R' T E B M hX i' j' A'₀ A'₁ r'₀ r'₁)
theorem actual_canonical_original_class (h:PHom u.path v.path):PHom u.canonical.path v.canonical.path:=by
  have h₁:=phom_trans u.trimClass (phom_trans h (phom_symm v.trimClass))
  have h₂:=phom_map_homeo T.symm h₁
  simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using h₂
theorem actual_canonical_original_rev_class(h:PHom u.path (v.path∘revJ)):
    PHom u.canonical.path (v.canonical.path∘revJ):=by
  have hv:PHom (T∘(v.canonical.path∘revJ)) (v.path∘revJ):=phom_rev v.trimClass
  have h₁:=phom_trans u.trimClass (phom_trans h (phom_symm hv))
  have h₂:=phom_map_homeo T.symm h₁
  simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using h₂
end
end GeneralMultibrot.ActualPrimitiveAttachedMarkedClass
#print axioms GeneralMultibrot.ActualPrimitiveAttachedMarkedClass.actual_original_proper_class_marked
#print axioms GeneralMultibrot.ActualPrimitiveAttachedMarkedClass.actual_canonical_original_class
