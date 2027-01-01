/-
Private general-degree Multibrot AL4.3/6. Every genuinely
completed cusp-avoiding path in a sewn physical filled domain
has its exact two actual ordinary marked side labels and the
actual source lift class, including actual deck turn or actual
nontrivial far-side transition. Both physical marks are
derived from endpoint access and distinct landing uniqueness.
No global projection injectivity or LC is used.
-/
module
public import GeneralMultibrot.CanonicalActualSewnRayFamilyGaps
public import GeneralMultibrot.CanonicalActualTwoInnerGapClass

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks GeneralMultibrot.CanonicalActualSewnFiniteGaps
open GeneralMultibrot.PrimitiveExteriorAccess.ExteriorStrip (shifted_fundamental)
noncomputable section
namespace GeneralMultibrot.CanonicalActualSewnGapSideClass
set_option maxHeartbeats 2200000

/-- A genuine ordinary mark of a completed source gap is not a
physical cusp-ray mark when its landing point misses the actual
cusp vertices. The cap image of the original completed ray is
used for the distinct physical landing theorem in the source.
-/
theorem actual_sewn_gap_start_not_cusp_mark {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K M:Set ℂ}(H:ℂ≃ₜℂ)(hK:IsCompact K)(hKF:K⊆filledJuliaSet d c)(hMK:M⊆K)
    {φ θ P:ℂ→ℂ}{h:ℝ}(E:ExteriorPair (H '' K) φ θ)(R:ReflectedOrdinaryEnd θ P h)
    {p q:ℂ}(γ:Path p q)(hp:p∈H '' K)(hpM:p∉H '' M)
    (hγ:∀t∈Ioo (0:I) 1,γ t∈(H '' K)ᶜ){x:ℝ}
    (hPhase:Tendsto (θ∘γ.extend) (𝓝[>] 0) (𝓝 (R.axisPhase x))):
    x∉actualSewnRealRayMarks hd c M H R:=by
  rintro ⟨u,v,hu,hv,hLand,hOrd⟩
  let a:=extendLanding (rayPt (fun(w:ℂ × ℂ)=>globalChi d hd w.1 w.2) c u) v
  let r:=H∘a
  have ha:Continuous a:=continuous_extendLanding (continuousOn_ray hd (globalChart d hd) hc hu) hLand
  have ar:r 0=H v:=by simp [r,a,extendLanding]
  have hr:Continuous r:=H.continuous.comp ha
  have hrK:r 0∈H '' K:=by rw [ar];exact mem_image_of_mem _ (hMK hv)
  have hpNe:p≠r 0:=fun he=>hpM (by rw [he,ar];exact mem_image_of_mem _ hv)
  have hOut:∀t∈Ioc (0:ℝ) 1,r t∈(H '' K)ᶜ:=by
    intro t ht
    rintro ⟨w,hw,he⟩
    have he':w=a t:=H.injective he
    rw [he'] at hw
    change extendLanding _ v t∈K at hw
    rw [extendLanding,if_pos ht.1] at hw
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc hu ht.1 (hKF hw)
  have hLim:Tendsto (θ∘r) (𝓝[>] 0) (𝓝 (R.axisPhase x)):=by
    refine hOrd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [Function.comp_def,r,a,extendLanding,show 0<t from ht]
  exact (actual_gap_start_phase_not_cusp E (hK.image H.continuous) γ hp hγ hr hrK hOut hpNe
    (R.axisPhase_norm x) (R.axisPhase_norm x) hPhase hLim) rfl

/-- Every point not in the exact complete sorted ray mark set
belongs to an actual translated side, for ANY fundamental
base turn (not a preassigned equally spaced list). -/
theorem actual_sorted_nonmark_side {m:ℕ}(hm:0<m)(r:ℕ→ℝ)
    (hlt:∀j<m,r j<r (j+1))(hper:r m=r 0+1){D:Set ℝ}
    (hD:∀x:ℝ,x∈D↔∃j:Fin m,∃n:ℤ,x=r j+n){x:ℝ}(hx:x∉D):
    ∃j:Fin m,∃n:ℤ,x∈Ioo (r j+n) (r (j+1)+n):=by
  obtain ⟨n,hn,hn'⟩:=shifted_fundamental (r 0) x
  let z:=x-(n:ℝ)
  have hz:z∈Ico (r 0) (r 0+1):=⟨by dsimp [z];linarith,by dsimp [z];push_cast at hn';linarith⟩
  have hCut (i:ℕ)(hi:i<m):z≠r i:=by
    intro he
    exact hx ((hD x).mpr ⟨⟨i,hi⟩,n,by dsimp [z] at he;linarith⟩)
  obtain ⟨i,hi⟩:=sorted_phase_interval hm r hlt hper hz hCut
  exact ⟨i,n,⟨by dsimp [z] at hi;linarith [hi.1],by dsimp [z] at hi;linarith [hi.2]⟩⟩

/-- Actual completed path between selected marked genuine inner
islands. Even for infinitely many accumulating contact gaps,
each actual gap separately receives its exact ordinary side
labels and actual complete lifted class in the full end system.
-/
theorem actual_completed_sewn_gap_full_class {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {ι:Type*}{Y K K' M M':Set ℂ}(H₀:ℂ≃ₜℂ)
    (hK:IsCompact K)(hK':IsCompact K')(hKF:K⊆filledJuliaSet d c)(hKF':K'⊆filledJuliaSet d c)
    (hMK:M⊆K)(hMK':M'⊆K')
    {φ θ φ' θ':ℂ→ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}{N:ι→Filter ℂ}
    (H:Sys Y N P h)(hY:IsOpen Y){i j:ι}
    (E:ExteriorPair (H₀ '' K) φ θ)(E':ExteriorPair (H₀ '' K') φ' θ')
    (hYK:Y⊆(H₀ '' K)ᶜ)(hYK':Y⊆(H₀ '' K')ᶜ)
    (R:ReflectedOrdinaryEnd θ (P i) (h i))(R':ReflectedOrdinaryEnd θ' (P j) (h j))
    {m n:ℕ}(r r':ℕ→ℝ)
    (hm:0<m)(hn:0<n)
    (hlt:∀k<m,r k<r (k+1))(hlt':∀k<n,r' k<r' (k+1))
    (hper:r m=r 0+1)(hper':r' n=r' 0+1)
    (hMarks:∀x:ℝ,x∈actualSewnRealRayMarks hd c M H₀ R↔∃v:Fin m,∃k:ℤ,x=r v+k)
    (hMarks':∀x:ℝ,x∈actualSewnRealRayMarks hd c M' H₀ R'↔∃v:Fin n,∃k:ℤ,x=r' v+k)
    {p q:ℂ}(γ:Path p q)
    (hp:p∈H₀ '' K)(hpM:p∉H₀ '' M)(hq:q∈H₀ '' K')(hqM:q∉H₀ '' M')
    (hγ:∀t∈Ioo (0:I) 1,γ t∈Y):
    ∃x y:ℝ,∃u:Fin m,∃v:Fin n,∃a b:ℤ,
      x∈Ioo (r u+a) (r (u+1)+a)∧y∈Ioo (r' v+b) (r' (v+1)+b)∧
      ∃T T',∃L:Lift (P i) (P j) (h i) (h j) T T',
        ∃e:ℝ,∃β:ProperIdealPath (h i) 0 e univ univ,
          β.path 0=(x:ℂ)∧(∀t∈Ioo (0:I) 1,P i (β.path t)=γ t)∧
          ((i=j∧e=0∧∃k:ℤ,β.path 1=((y-(k:ℝ)):ℂ)∧(∀z∈S (h i),T z=z+k))∨
            (e=h i∧Nt (h i) (h j) T∧(β.path 1).re∈Jv (h i) (h j) T∧
              Tendsto T (𝓝[S (h i)] (β.path 1)) (𝓝[S (h j)] (y:ℂ)))):=by
  obtain ⟨x,hx⟩:=actual_completed_gap_initial_ordinary E (hK.image H₀.continuous) R γ hp (fun t ht=>hYK (hγ t ht))
  obtain ⟨y,hy⟩:=actual_completed_gap_final_ordinary E' (hK'.image H₀.continuous) R' γ hq (fun t ht=>hYK' (hγ t ht))
  have hxN:=actual_sewn_gap_start_not_cusp_mark hd hc H₀ hK hKF hMK E R γ hp hpM (fun t ht=>hYK (hγ t ht)) hx
  have hyRev:Tendsto (θ'∘γ.symm.extend) (𝓝[>] (0:ℝ)) (𝓝 (R'.axisPhase y)):=by
    refine (hy.comp approach_flip_zero).congr ?_
    intro t
    change θ' (γ.extend (1-t))=θ' (γ.symm.extend t)
    rw [Path.extend_symm_apply]
  have hyN:=actual_sewn_gap_start_not_cusp_mark hd hc H₀ hK' hKF' hMK' E' R'
    γ.symm hq hqM (fun t ht=>hYK' (hγ (unitInterval.symm t) (by
      change 0<1-(t:ℝ)∧1-(t:ℝ)<1
      exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩))) hyRev
  obtain ⟨u,a,hu⟩:=actual_sorted_nonmark_side hm r hlt hper hMarks hxN
  obtain ⟨v,b,hv⟩:=actual_sorted_nonmark_side hn r' hlt' hper' hMarks' hyN
  have hMap:MapsTo γ.extend (Ioo (0:ℝ) 1) Y:=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hγ _ ht
  obtain ⟨T,T',L,e,β,hβ0,hβ,hClass⟩:=actual_two_chosen_inner_gap_marked_class H hY E E' hYK hYK' R R' x y
    γ.continuous_extend.continuousOn hMap hx hy
  exact ⟨x,y,u,v,a,b,hu,hv,T,T',L,e,β,hβ0,fun t ht=>by rw [hβ t ht,Path.extend_apply _ t.2],hClass⟩

end GeneralMultibrot.CanonicalActualSewnGapSideClass
