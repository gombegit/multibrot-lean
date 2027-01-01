/- S5 exact whole-class equivalence from one literal physical
proper reference pinned in the common global star cover. The
same full actual reference, transported by the chosen topological
cover square, determines the analytic source pair up to both
true integer deck shifts. Source-only. -/
module
public import GeneralMultibrot.ActualALStarSectorGlobalPin
public import GeneralMultibrot.ActualALTopologicalReference
public import GeneralMultibrot.CanonicalActualIntrinsicPathUniqueness
public import GeneralMultibrot.ActualALReferenceExactClass

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalActualALClassType
open GeneralMultibrot.CanonicalActualIntrinsicPathUniqueness
open GeneralMultibrot.ActualGlobalFlowerWidth GeneralMultibrot.ActualALTopologicalEndTransport
open GeneralMultibrot.ActualALTopologicalClassDictionary
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 1800000

/-- Two actual pinned marked lines of one common global lift
specify the exact original proper Arc class, because the two
real deck offsets agree on a literal interior point. -/
theorem actual_AL_star_pair_eqv_from_pins {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h){base:ι}{T₀ R₀ T₁ R₁:ℂ→ℂ}
    (L₀:Lift (P a.e) (P base) (h a.e) (h base) T₀ R₀)
    (L₁:Lift (P a.f) (P base) (h a.f) (h base) T₁ R₁)(hef:a.e≠a.f)
    {J K:Set ℝ}(α:ProperIdealPath (h a.e) 0 (h a.e) J K)(n m:ℤ)
    (hPin:∀t∈Ioo (0:I) 1,T₀ (α.path t+n)=T₁ (a.T (α.path t)+m)):
    a.Eqv (global_pair_arc H L₀ L₁ hef):=by
  let b:=global_pair_arc H L₀ L₁ hef
  let t:I:=⟨1/2,by norm_num,by norm_num⟩
  have ht:t∈Ioo (0:I) 1:=by change (0:ℝ)<1/2 ∧ (1:ℝ)/2<1; norm_num
  have hAt:b.T (α.path t+n)=a.T (α.path t)+m:=by
    change R₁ (T₀ (α.path t+n))=a.T (α.path t)+m
    rw [hPin t ht,L₁.l _ (CanonicalIdeal.add_mem (a.L.m (α.interior t ht)) m)]
  refine ⟨rfl,rfl,n,m,(H.af a.f).uniq (convex_S _).isPreconnected
    (b.L.d.continuousOn.comp (continuous_id.add continuous_const).continuousOn (fun z hz=>CanonicalIdeal.add_mem hz n))
    (a.L.d.continuousOn.add continuousOn_const) (fun z hz=>b.L.m (CanonicalIdeal.add_mem hz n)) ?_
    (α.interior t ht) hAt⟩
  intro z hz
  exact ((b.L.c _ (CanonicalIdeal.add_mem hz n)).trans ((H.af a.e).per hz n)).trans
    (((H.af a.f).per (a.L.m hz) m).trans (a.L.c _ hz)).symm

/-- Exact oriented equivalence of two true proper lifts of the
SAME literal proper physical path. Their finite far labels are
taken from the actual full inverse boundary theorem. -/
theorem actual_AL_same_proper_reference_eqv {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a b:Arc P h)
    (α:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (β:ProperIdealPath (h b.e) 0 (h b.e) univ b.J)
    (hPhys:∀t∈Ioo (0:I) 1,P a.e (α.path t)=P b.e (β.path t)):a.Eqv b:=by
  obtain ⟨x,hx⟩:=a.up H α.finish.1
  obtain ⟨y,hy⟩:=b.up H β.finish.1
  have hA:α.path 1=((α.path 1).re:ℂ)+h a.e*Complex.I:=by apply Complex.ext <;> simp [α.finish.2]
  have hB:β.path 1=((β.path 1).re:ℂ)+h b.e*Complex.I:=by apply Complex.ext <;> simp [β.finish.2]
  rw [←hA] at hx
  rw [←hB] at hy
  obtain ⟨he,hf,n,m,_,_,hDeck⟩:=actual_equal_nontrivial_path_decks H a b α β hPhys
    (hx.comp (actual_AL_terminal_strip_limit α)) (hy.comp (actual_AL_terminal_strip_limit β))
  exact ⟨he,hf,n,m,hDeck⟩

/-- The true analytic source H1 reference is the transported
model opposite-pair class. The `ArcImage` is the exact common
cover square, so no independent arc or model modulus is used. -/
theorem actual_AL_transferred_literal_pair_eqv {ι:Type*}{Y Y':Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{F:ℂ→ℂ}(H:Sys Y N P h)(K:Sys Y' N' Q k)
    (E:∀i,TopologicalEndTransport (P i) (Q i) F (h i) (k i))
    (a a':Arc P h)(B:ArcImage E a')(b:Arc Q k)(hA:a.Eqv a')
    (α:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (β:ProperIdealPath (k b.e) 0 (k b.e) univ b.J)
    (hPhys:∀t∈Ioo (0:I) 1,Q b.e (β.path t)=F (P a.e (α.path t))):b.Eqv B.arc:=by
  obtain ⟨he,hf,n,m,hDeck⟩:=hA
  obtain ⟨α',_,hα'⟩:=actual_AL_exact_oriented_reference_rebase H he hf n m hDeck α
  obtain ⟨β',_,hβ'⟩:=actual_AL_transport_proper_arc_reference H K E a' B α'
  exact actual_AL_same_proper_reference_eqv K b B.arc β β' (fun t ht=>
    (hPhys t ht).trans ((hβ' t ht).trans (congrArg F (hα' t ht))).symm)

end GeneralMultibrot.ActualALMeasuredSelection
