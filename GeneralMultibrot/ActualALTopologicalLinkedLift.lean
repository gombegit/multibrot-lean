/- S5 exact topological transfer of an already chosen universal
cover transition and its full finite ordinary HP mark. The
physical lift is pinned at one genuine interior point; no QC
metric distortion or global identification of projected surfaces.
Source-only post-rollback recovery. -/
module
public import GeneralMultibrot.ActualALAlignedTopologicalInverse
public import GeneralMultibrot.CanonicalOrdinaryDeckFree
public import GeneralMultibrot.ActualGlobalFlowerWidth

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualALTopologicalEndTransport GeneralMultibrot.ActualGlobalFlowerWidth
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 1600000

/-- Actual common-cover transition, including the case where the
marked local end itself is the common base. -/
theorem actual_AL_topological_any_lift_square {ι:Type*}{Y Y':Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(H:Sys Y N P h)(K:Sys Y' N' Q k)
    (E:∀i,TopologicalEndTransport (P i) (Q i) J (h i) (k i))
    {e f:ι}{T R:ℂ→ℂ}(L:Lift (P e) (P f) (h e) (h f) T R):
    ∃U V,Lift (Q e) (Q f) (k e) (k f) U V∧
      ∀z∈S (h e),U ((E e).T z)=(E f).T (T z):=by
  let z₀:ℂ:=(h e/2:ℝ)*I
  have hz:z₀∈S (h e):=by change 0<z₀.im∧z₀.im<h e;simp [z₀,H.pos]
  have hw:T z₀∈S (h f):=L.m hz
  have hSame:Q e ((E e).T z₀)=Q f ((E f).T (T z₀)):=by
    rw [(E e).phys _ hz,(E f).phys _ hw,L.c _ hz]
  obtain ⟨U,V,L',h0⟩:=(K.af e).exists_lift (K.af f) ((E e).maps hz) ((E f).maps hw) hSame
  refine ⟨U,V,L',?_⟩
  exact (K.af f).uniq (convex_S _).isPreconnected
    (L'.d.continuousOn.comp (E e).cont (E e).maps)
    ((E f).cont.comp L.d.continuousOn L.m) (L'.m.comp (E e).maps)
    (fun z hz=>by rw [L'.c _ ((E e).maps hz),(E e).phys _ hz,(E f).phys _ (L.m hz),L.c _ hz]) hz h0

/-- The actual full finite ordinary HP limit is preserved through
this topological transport, using the genuine marked inverse
limit of the original global HP end chart. The common cover need
not map onto the larger analytic target. -/
theorem actual_AL_transferred_HP_mark_limit {ι:Type*}{Y Y':Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(H:Sys Y N P h)(K:Sys Y' N' Q k)
    (E:∀i,TopologicalEndTransport (P i) (Q i) J (h i) (k i))
    {e f:ι}{T R U V:ℂ→ℂ}(L:Lift (P e) (P f) (h e) (h f) T R)
    (L':Lift (Q e) (Q f) (k e) (k f) U V)
    (hSq:∀z∈S (h e),U ((E e).T z)=(E f).T (T z))(x:ℝ):
    Tendsto (se (k f)∘(E f).T∘sl (h f))
      (𝓝[upperHP] (hpEndMark H L x:ℂ)) (𝓝 (hpEndMark K L' ((E e).b x):ℂ)):=by
  have hInv: Tendsto (R∘sl (h f)) (𝓝[upperHP] (hpEndMark H L x:ℂ)) (𝓝[S (h e)] (x:ℂ)):=
    (hpEndOrdinaryPoint H L x).inverse_limit
  have hLow:=topological_transport_low_within (E e) x
  have hLim:=((hpEndOrdinaryPoint K L' ((E e).b x)).lim).comp (hLow.comp hInv)
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz':sl (h f) z∈S (h f):=sl_maps (H.pos f) hz
  change se (k f) (U ((E e).T (R (sl (h f) z))))=se (k f) ((E f).T (sl (h f) z))
  rw [hSq _ (L.m' hz'),L.r _ hz']

/-- Opposite whole-end transition square from two chosen common
lift squares. This pins the true transported model Arc to the
source's chosen global pair Arc, before any metric comparison. -/
theorem actual_AL_transferred_pair_square {ι:Type*}{Y Y':Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(H:Sys Y N P h)(K:Sys Y' N' Q k)
    (E:∀i,TopologicalEndTransport (P i) (Q i) J (h i) (k i))
    {e f base:ι}{T₀ R₀ T₁ R₁ U₀ V₀ U₁ V₁:ℂ→ℂ}
    (L₀:Lift (P e) (P base) (h e) (h base) T₀ R₀)
    (L₁:Lift (P f) (P base) (h f) (h base) T₁ R₁)
    (M₀:Lift (Q e) (Q base) (k e) (k base) U₀ V₀)
    (M₁:Lift (Q f) (Q base) (k f) (k base) U₁ V₁)
    (h₀:∀z∈S (h e),U₀ ((E e).T z)=(E base).T (T₀ z))
    (h₁:∀z∈S (h f),U₁ ((E f).T z)=(E base).T (T₁ z))(hef:e≠f):
    ∀z∈S (h e),(global_pair_arc K M₀ M₁ hef).T ((E e).T z)=
      (E f).T ((global_pair_arc H L₀ L₁ hef).T z):=by
  intro z hz
  change V₁ (U₀ ((E e).T z))=(E f).T (R₁ (T₀ z))
  have hEq:=h₁ _ (L₁.m' (L₀.m hz))
  rw [L₁.r _ (L₀.m hz)] at hEq
  rw [h₀ _ hz,←hEq,M₁.l _ ((E f).maps (L₁.m' (L₀.m hz)))]

end GeneralMultibrot.ActualALMeasuredSelection
