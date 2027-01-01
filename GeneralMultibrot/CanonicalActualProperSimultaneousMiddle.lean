/-
Private general-degree Multibrot AL6.6. Individual genuine proper
flower-class representatives avoiding each true physical standard
cut imply one jointly avoiding actual finite lifted middle path
whose endpoints remain in any sufficiently narrow SAME pair of
canonical lower/far collar regions. Both collar connectednesses
are derived from true strip coordinates and the true far lift.
-/
module
public import GeneralMultibrot.CanonicalActualProperCollarTruncation

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalActualProperCollarTruncation GeneralMultibrot.CanonicalActualStripStandardAvoidance
noncomputable section
namespace GeneralMultibrot.CanonicalActualProperSimultaneousMiddle
set_option maxHeartbeats 1500000

/-- All actual cut-free proper-class witnesses are truncated in the
same actual lower/far collar regions, then simultaneously joined. -/
theorem actual_proper_arc_simultaneous_middle {ι κ:Type*}[Finite κ]
    {Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(hY:IsOpen Y)(a:Arc P h)
    {τ υ:ℝ}(hτ:0<τ)(hτh:τ<h a.e)(hυ:0<υ)(hυh:υ<h a.f)
    (ℓ:κ→ℝ→Y)(hℓ:∀j,IsClosedEmbedding (ℓ j))
    (hDis:∀i j,i≠j→Disjoint (range (ℓ i)) (range (ℓ j)))
    (hEach:∀j,∃β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
      ∀(t:I)(ht:t∈Ioo (0:I) 1),((H.af a.e).maps.restrict:S (h a.e)→Y) ⟨β.path t,β.interior t ht⟩∉range (ℓ j)):
    ∃u:S (h a.e), (u:ℂ)∈S τ∧∃v:S (h a.e),a.T v∈S υ∧
      ∃γ:Path u v,∀t,((H.af a.e).maps.restrict:S (h a.e)→Y) (γ t)∉⋃j,range (ℓ j):=by
  let U:Set (S (h a.e)):=(Subtype.val:S (h a.e)→ℂ) ⁻¹' S τ
  let V:Set (S (h a.e)):=(fun z:S (h a.e)=>a.T z) ⁻¹' S υ
  have hUo:IsOpen U:=(isOpen_S _).preimage continuous_subtype_val
  have hVo:IsOpen V:=(isOpen_S _).preimage
    (continuousOn_iff_continuous_domRestrict.mp a.L.d.continuousOn)
  have hSubU:S τ⊆S (h a.e):=fun z hz=>⟨hz.1,hz.2.trans hτh⟩
  have hSubV:S υ⊆S (h a.f):=fun z hz=>⟨hz.1,hz.2.trans hυh⟩
  let f:S τ→S (h a.e):=fun z=>⟨z,hSubU z.2⟩
  let g:S υ→S (h a.e):=fun z=>⟨a.T' z,a.L.m' (hSubV z.2)⟩
  have hUeq:U=range f:=by
    ext z;constructor
    · intro hz;exact ⟨⟨z,hz⟩,Subtype.ext rfl⟩
    · rintro ⟨w,rfl⟩;exact w.2
  have hVeq:V=range g:=by
    ext z;constructor
    · intro hz;exact ⟨⟨a.T z,hz⟩,Subtype.ext (a.L.l z z.2)⟩
    · rintro ⟨w,rfl⟩;change a.T (a.T' w)∈S υ;rw [a.L.r _ (hSubV w.2)];exact w.2
  haveI:PreconnectedSpace (S τ):=isPreconnected_iff_preconnectedSpace.mp (convex_S τ).isPreconnected
  haveI:PreconnectedSpace (S υ):=isPreconnected_iff_preconnectedSpace.mp (convex_S υ).isPreconnected
  have hf:Continuous f:=continuous_subtype_val.subtype_mk _
  have hg:Continuous g:=((continuousOn_iff_continuous_domRestrict.mp (a.L.d'.continuousOn.mono hSubV))).subtype_mk _
  have hUc:IsPreconnected U:=hUeq.symm ▸ isPreconnected_range hf
  have hVc:IsPreconnected V:=hVeq.symm ▸ isPreconnected_range hg
  let u:S τ:=⟨(τ/2:ℝ)*Complex.I,by simp [S,hτ,half_pos hτ,half_lt_self hτ]⟩
  let v:S υ:=⟨(υ/2:ℝ)*Complex.I,by simp [S,hυ,half_pos hυ,half_lt_self hυ]⟩
  have hUn:U.Nonempty:=hUeq.symm ▸ ⟨f u,mem_range_self u⟩
  have hVn:V.Nonempty:=hVeq.symm ▸ ⟨g v,mem_range_self v⟩
  have hEach'(j:κ):∃u∈U,∃v∈V,∃γ:Path u v,∀t,((H.af a.e).maps.restrict:S (h a.e)→Y) (γ t)∉range (ℓ j):=by
    obtain ⟨β,he⟩:=hEach j
    exact actual_proper_arc_collar_truncation H a hτ hυ β he
  exact actual_strip_all_standard_avoidance (H.af a.e) hY ℓ hℓ hDis hUo hUc hUn hVo hVc hVn hEach'

end GeneralMultibrot.CanonicalActualProperSimultaneousMiddle
