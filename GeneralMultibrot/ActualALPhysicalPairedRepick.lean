/- Paired physical rank/geometric vertical re-pick in the SAME
actual full coarse complement. The geometric path is replaced
by the simple geodesic disjoint from the fixed class family.
The rank path is replaced by a radial-first cut-free slide
with no increased number of actual physical cut visits.
Both exact lower and upper proper coordinates, both physical
endpoints and the geometric representative are synchronized.
Recovered source pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALFixedFamilyOuterRepick
public import GeneralMultibrot.ActualALCompletedPickedVerticalExact
public import GeneralMultibrot.ActualALCompletedRankRepick
public import GeneralMultibrot.ActualALPinVerticalFar

@[expose] public section
open Set Filter Topology Function Complex unitInterval Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.ActualALProperPathCommonHP
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4100000

/-- The literal HP path is simple when its physical projection
is simple on the open interval and its distinct endpoints
are actual real ideal marks. -/
theorem actual_AL_simple_HP_from_physical {F:ℂ→ℂ}{x y:ℝ}(hxy:x≠y)
    (τ:Path (x:ℂ) (y:ℂ))(hτ:∀t∈Ioo (0:I) 1,τ t∈upperHP)
    (hPhys:InjOn (F∘τ) (Ioo (0:I) 1)):
    Injective τ:=by
  intro s t he
  by_cases hs:s∈Ioo (0:I) 1
  · by_cases ht:t∈Ioo (0:I) 1
    · exact hPhys hs ht (congrArg F he)
    · have ht':t=0∨t=1:=by
        by_contra hn
        push_neg at hn
        exact ht ⟨lt_of_le_of_ne t.2.1 (Ne.symm hn.1),lt_of_le_of_ne t.2.2 hn.2⟩
      have hz:0<(τ s).im:=(hτ s hs)
      rcases ht' with rfl|rfl <;> rw [he] at hz <;> simp at hz
  · by_cases ht:t∈Ioo (0:I) 1
    · have hs':s=0∨s=1:=by
        by_contra hn
        push_neg at hn
        exact hs ⟨lt_of_le_of_ne s.2.1 (Ne.symm hn.1),lt_of_le_of_ne s.2.2 hn.2⟩
      have hz:0<(τ t).im:=(hτ t ht)
      rcases hs' with rfl|rfl <;> rw [←he] at hz <;> simp at hz
    · have hs':s=0∨s=1:=by
        by_contra hn;push_neg at hn
        exact hs ⟨lt_of_le_of_ne s.2.1 (Ne.symm hn.1),lt_of_le_of_ne s.2.2 hn.2⟩
      have ht':t=0∨t=1:=by
        by_contra hn;push_neg at hn
        exact ht ⟨lt_of_le_of_ne t.2.1 (Ne.symm hn.1),lt_of_le_of_ne t.2.2 hn.2⟩
      rcases hs' with rfl|rfl <;> rcases ht' with rfl|rfl <;> try rfl
      · exact False.elim (hxy (ofReal_injective (by simpa using he)))
      · exact False.elim (hxy ((ofReal_injective (by simpa using he)).symm))

/-- Return one measured rank and one physical geometric path
with the same actual low real and exact upper ideal points.
The designated compact K is the actual near hole of Sys;
C is the union of the actual earlier ray cuts. -/
theorem actual_AL_repick_paired_vertical
    {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {H₀:ℝ}(hH:0<H₀){Y K C:Set ℂ}(hY:IsOpen Y)(hBY:IsBounded Y)
    (hYU:Y⊆{z:ℂ|greenPotential d c z<H₀})(hC:IsClosed C)(hKC:Disjoint K C)
    {ι:Type*}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)
    {b:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀(e:ι)(j:ℕ),j<num e → r e j<r e (j+1))(hm:∀e,r e (num e)=r e 0+1)
    (base:ι){F:Finset (IntrinsicClass P h b)}{Bad:Set ℂ}
    (G:FixedHorizontalFamily H num r hr hm base F Bad)
    {i out:ι}(he:i≠out)(hN:N i=𝓝ˢ K)
    (O:OuterGreenMark hd c H₀ (P out) (h out))
    (hInner:∀x:↥F,out≠(G.J x).first.e∧out≠(G.J x).last.e)
    (j:(actualIncreasingSidePartition num r hr hm).Side i)(n:ℤ)
    (α τ:ProperIdealPath (h i) 0 (h i) univ univ)
    (hα:(α.path 0).re∈Ioo ((actualIncreasingSidePartition num r hr hm).lo i j+n)
      ((actualIncreasingSidePartition num r hr hm).hi i j+n))
    (hτ:(τ.path 0).re∈Ioo ((actualIncreasingSidePartition num r hr hm).lo i j+n)
      ((actualIncreasingSidePartition num r hr hm).hi i j+n))
    (hUpper:τ.path 1=α.path 1)
    {p₀ p₁ q:ℂ}(rank:Path p₀ q)(geom:Path p₁ q)(hq:greenPotential d c q=H₀)
    (hRank:∀t∈Ioo (0:I) 1,rank t=P i (α.path t))
    (hGeom:∀t∈Ioo (0:I) 1,geom t=P i (τ.path t))(hg:Injective geom)
    (hFin:{t:I|t∈Ioo (0:I) 1∧P i (α.path t)∈C}.Finite)
    (hAvoid:∀x:↥F,actualIntrinsicProperTest (paddedLo num r) (paddedHi num r) x.val
      (fun _ z=>z∉geom '' Ioo (0:I) 1)):
    ∃p∉Bad,∃α' τ':ProperIdealPath (h i) 0 (h i) univ univ,∃rank' geom':Path p q,
      α'.path 0=τ'.path 0∧α'.path 1=α.path 1∧τ'.path 1=α.path 1∧
      (α'.path 0).re∈Ioo ((actualIncreasingSidePartition num r hr hm).lo i j+n)
        ((actualIncreasingSidePartition num r hr hm).hi i j+n)∧
      (∀t∈Ioo (0:I) 1,rank' t=P i (α'.path t))∧
      (∀t∈Ioo (0:I) 1,geom' t=P i (τ'.path t))∧
      InjOn geom' (Ioo (0:I) 1)∧
      {t:I|t∈Ioo (0:I) 1∧rank' t∈C}.Finite∧
      {t:I|t∈Ioo (0:I) 1∧rank' t∈C}.ncard≤{t:I|t∈Ioo (0:I) 1∧P i (α.path t)∈C}.ncard∧
      (∀x:↥F,Disjoint (geom' '' Ioo (0:I) 1) ((G.C x).γ '' Ioo (0:I) 1))∧
      Tendsto (fun t:ℝ=>P i ((((α'.path 0).re):ℂ)+t*Complex.I)) (𝓝[>] 0) (𝓝 p):=by
  obtain ⟨T,T',L,y,hFar,hPhys⟩:=actual_AL_pin_completed_vertical_far hd hc hH hY hYU H he O α rank hq hRank
  obtain ⟨U,U',L₀⟩:=actual_AL_common_base_lift H base i
  let V:LiftedHPSide H (actualIncreasingSidePartition num r hr hm) base:=⟨i,j,n,U,U',L₀⟩
  let L₁:=L.symm.trans L₀
  have hComm:∀z∈S (h i),(U∘T') (T z)=U z:=by
    intro z hz;change U (T' (T z))=U z;rw [L.l _ hz]
  let w:=hpEndMark H L₁ y
  let m:HPOrdinaryPoint H base w:=hpEndOrdinaryPoint H L₁ y
  let v:=hpEndMark H L₀ (τ.path 0).re
  have hV:v∈V.ideal:=⟨(τ.path 0).re,hτ,rfl⟩
  have hFar':Tendsto T (𝓝[S (h i)] (τ.path 1)) (𝓝[S (h out)] (y:ℂ)):=hUpper.symm ▸ hFar
  obtain ⟨ω,hω,_,hωP⟩:=actual_proper_marked_to_common_HP H L L₀ L₁ hComm τ
    (hFar'.comp (actual_AL_terminal_strip_limit τ))
  have hωProj:∀t∈Ioo (0:I) 1,physicalHP (P base) (h base) (ω t)=geom t:=by
    intro t ht;rw [hωP t ht,←hGeom t ht]
  have hωI:InjOn (physicalHP (P base) (h base)∘ω) (Ioo (0:I) 1):=by
    intro s hs t ht hst
    apply hg
    change physicalHP (P base) (h base) (ω s)=physicalHP (P base) (h base) (ω t) at hst
    rwa [hωProj s hs,hωProj t ht] at hst
  have hNe:v≠w:=fun h=>actual_HP_foreign_mark_not_in_side m V he.symm (h ▸ hV)
  have hωSimple:=actual_AL_simple_HP_from_physical hNe ω hω hωI
  have hImage:(physicalHP (P base) (h base)∘ω) '' Ioo (0:I) 1=geom '' Ioo (0:I) 1:=
    (show EqOn (physicalHP (P base) (h base)∘ω) geom (Ioo (0:I) 1) from hωProj).image_eq
  have hAvoid':∀x:↥F,actualIntrinsicProperTest (paddedLo num r) (paddedHi num r) x.val
      (fun _ z=>z∉(physicalHP (P base) (h base)∘ω) '' Ioo (0:I) 1):=by rw [hImage];exact hAvoid
  obtain ⟨p,hp,C₀,hDis,hRad⟩:=actual_AL_fixed_family_exact_outer_repick H hBY num r hr hm base
    G V m hV he.symm hInner ω hωSimple hω hωI hAvoid'
    (hPhys ▸ actual_AL_outer_mark_radial_landing hd hc hH O y)
  have hComm':∀z∈S (h out),V.T' ((U∘T') z)=T' z:=by
    intro z hz;change U' (U (T' z))=T' z;exact L₀.l _ (L.m' hz)
  have hEndInv:Tendsto T' (𝓝[S (h out)] (y:ℂ)) (𝓝 (α.path 1)):=by
    rcases H.dich L with hN'|⟨hEq,_,_⟩
    · let D:Arc P h:=⟨i,out,T,T',L,hN'⟩
      obtain ⟨u,_,_,_,hInv,_⟩:=actual_far_boundary_both H D
      have hEq:α.path 1=(u y:ℂ)+(h i:ℂ)*Complex.I:=actual_proper_far_coordinate_eq (a:=D) hInv α hFar
      rw [hEq]
      exact (hInv y).mono_right nhdsWithin_le_nhds
    · exact False.elim (he hEq)
  obtain ⟨τ',hτ0,hτ1,hτP,_⟩:=actual_AL_complete_picked_vertical_exact H L hComm' C₀ α.finish.2 hEndInv
  let AC:AF Y (𝓝ˢ K) (P i) (h i):=hN ▸ H.af i
  obtain ⟨α',rank',hα0,hα1,hαP,hF',hCount⟩:=actual_AL_completed_rank_repick hd hc hH AC L O hC hKC α hFar hFin hRad
  let R':Path p q:=rank'.cast rfl hPhys.symm
  refine ⟨p,hp,α',τ',R',C₀.γ,hα0.trans hτ0.symm,hα1,hτ1,?_,hαP,fun t ht=>(hτP t ht).symm,C₀.injectiveInterior,hF',hCount,hDis,?_⟩
  · rw [hα0,ofReal_re]
    change _<G.Q.pick i j+(n:ℝ)∧G.Q.pick i j+(n:ℝ)<_
    exact ⟨by linarith [(G.Q.mem i j).1],by linarith [(G.Q.mem i j).2]⟩
  · rw [hα0,ofReal_re]
    exact hRad

end GeneralMultibrot.ActualALMeasuredSelection
