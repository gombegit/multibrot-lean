/-
Both actual oriented logarithmic ends of a round-outer/analytic-inner
physical ring. At the inner end, lower strip exhaustion is the true
annular coverage theorem. At the outer end, a compact fundamental-band
bound forces uniform approach to the upper strip edge.
-/
module
public import GeneralMultibrot.ActualAnalyticDiskRing
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.AnnularMarking GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualAnnularAnalyticLift GeneralMultibrot.ActualAnalyticDiskRing
open GeneralMultibrot.AnalyticStripReflectionBound GeneralMultibrot.AnalyticStripBoundaryMarking
noncomputable section
namespace GeneralMultibrot.ActualAnalyticRingEnds
set_option maxHeartbeats 1000000

/-- Genuine inner end transition from the actual physical collar to
the actual annular coordinate. The reflected value is a marked increasing
angular parametrization with everywhere positive derivative. -/
theorem actual_inner_transition {m R:ℂ→ℂ} {r ρ h:ℝ} (hr:1<r) (hρ:0<ρ)
    (hm:DifferentiableOn ℂ m (ball (0:ℂ) r)) (hi:InjOn m (ball (0:ℂ) r))
    (hmap:MapsTo m (ball (0:ℂ) r) (ball 0 ρ)) (D:DiskRingData m ρ h R) :
    ∃ b>0,∃ F:ℂ→ℂ,Continuous F ∧ DifferentiableOn ℂ F (stripBand (-b) b) ∧
      InjOn F (stripBand (-b) b) ∧
      MapsTo F (verticalStrip b) (verticalStrip h) ∧
      (∀z∈verticalStrip b,R (F z)=m (annularExp z)) ∧
      (∀t:ℝ,F ((t:ℂ)*I)=(((F ((t:ℂ)*I)).im:ℝ):ℂ)*I) ∧
      (∀t:ℝ,F (((t+1:ℝ):ℂ)*I)=F ((t:ℂ)*I)+I) ∧
      StrictMono (fun t:ℝ=>(F ((t:ℂ)*I)).im) ∧
      (∀t:ℝ,∃ A>0,HasDerivAt (fun s:ℝ=>(F ((s:ℂ)*I)).im) A t) ∧
      (∀z∈stripBand (-b) 0,(F z).re<0) := by
  obtain ⟨b,hb,_,hEd,hEm,hEp,hEfib,hEW,hEnd⟩ := actual_inner_disk_collar hr hρ hm hi hmap
  have hq : m 0∈m '' closedBall (0:ℂ) 1 := mem_image_of_mem _ (by simp)
  have hRq : ∀z∈verticalStrip h,R z≠m 0 := fun z hz he=>(D.cover.maps hz).2 (he.symm ▸ hq)
  have hs : (b/2:ℝ)∈Ioo (0:ℝ) b := ⟨by linarith,by linarith⟩
  have hs' : ((b/2:ℝ):ℂ)∈verticalStrip b := by simpa [verticalStrip] using hs
  obtain ⟨L,hL⟩ := hEW _ hs'
  obtain ⟨T,hTd,hTi,hTm,hTE,hTp⟩ := actual_marked_annular_lift D.cover D.surj D.fibers hRq
    (D.winding _ hq) hEd hEm hEp hEfib hs' hL
  have hlow := actual_low_lift_approach D.fibers D.lowOnto hEm hTm hTE hEnd
  obtain ⟨F,hFc,hFd,hFe,hFi,hFa,hFp,hFmono,hFder,hFneg⟩ := actual_angular_lift hb hTd hTp
    (fun z hz=>(hTm hz).1) hlow hTi
  have hsub : verticalStrip (b/2)⊆verticalStrip b := fun z hz=>⟨hz.1,by linarith [hz.2]⟩
  refine ⟨b/2,by linarith,F,hFc,?_,?_,?_,?_,hFa,hFp,hFmono,hFder,?_⟩
  · simpa only [neg_div] using hFd
  · simpa only [neg_div] using hFi
  · intro z hz
    rw [hFe hz]
    exact hTm (hsub hz)
  · intro z hz
    rw [hFe hz]
    exact hTE z (hsub hz)
  · simpa only [neg_div] using hFneg

/-- Uniform upper radial bound away from the true annular top edge.
This follows from lower compact-end coverage and a compact real-band
fundamental rectangle (all deck translates removed by floor). -/
theorem radial_bound_away_from_top {m R:ℂ→ℂ} {ρ h a:ℝ}
    (D:DiskRingData m ρ h R) (ha:a<ρ)
    (hK: m '' closedBall (0:ℂ) 1 ⊆ ball 0 a) {ε:ℝ} (hε:0<ε) :
    ∃ B<ρ,∀z∈verticalStrip h,z.re≤h-ε→‖R z‖≤B := by
  have hn : ball (0:ℂ) a∈𝓝ˢ (m '' closedBall (0:ℂ) 1) :=
    mem_nhdsSet_iff_exists.mpr ⟨ball 0 a,isOpen_ball,hK,subset_rfl⟩
  obtain ⟨δ,hδ,hnear⟩ := D.lowEnd _ hn
  by_cases hb : h-ε<δ
  · exact ⟨a,ha,fun z hz hze=>(mem_ball_zero_iff.mp (hnear z hz (hze.trans_lt hb))).le⟩
  push_neg at hb
  let Q : Set ℂ := (fun t:ℝ×ℝ=>(t.1:ℂ)+(t.2:ℂ)*I) '' (Icc δ (h-ε)×ˢIcc (0:ℝ) 1)
  have hQc : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hQn : Q.Nonempty := ⟨_,⟨(δ,0),⟨⟨le_rfl,hb⟩,by simp⟩,rfl⟩⟩
  have hQs : Q⊆verticalStrip h := by
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    change 0<((x:ℂ)+(y:ℂ)*I).re ∧ ((x:ℂ)+(y:ℂ)*I).re<h
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,sub_self,sub_zero,add_zero]
    exact ⟨hδ.trans_le hx.1,by linarith [hx.2]⟩
  obtain ⟨x,hx,hmax⟩ := hQc.exists_isMaxOn hQn
    (D.cover.holo.continuousOn.norm.mono hQs)
  have hxB : ‖R x‖<ρ := mem_ball_zero_iff.mp (D.cover.maps (hQs hx)).1
  refine ⟨max a ‖R x‖,max_lt ha hxB,?_⟩
  intro z hz hze
  by_cases hzδ:z.re<δ
  · exact (mem_ball_zero_iff.mp (hnear z hz hzδ)).le.trans (le_max_left _ _)
  · push_neg at hzδ
    let n : ℤ := -⌊z.im⌋
    have hzQ : z+(n:ℂ)*I∈Q := by
      refine ⟨(z.re,z.im-(⌊z.im⌋:ℝ)),⟨⟨hzδ,hze⟩,?_⟩,?_⟩
      · exact ⟨by linarith [Int.floor_le z.im],by linarith [Int.lt_floor_add_one z.im]⟩
      · apply Complex.ext <;> simp [n,sub_eq_add_neg]
    have hm := hmax hzQ
    change ‖R (z+(n:ℂ)*I)‖≤‖R x‖ at hm
    rw [strip_period_int D.cover.period hz n] at hm
    exact hm.trans (le_max_right _ _)

/-- Positive physical winding of the ordinary outer circle about any
q strictly inside its inner radius. Explicit global logarithmic witness. -/
theorem round_outer_winding {a:ℝ} (ha:0<a) {q s:ℂ} (hq:‖q‖<a) (hs:0<s.re) :
    ∃L,WindingWitness (fun t:ℝ=>(a:ℂ)*annularExp (s+(t:ℂ)*I)) q 1 L := by
  let E : ℂ→ℂ := fun z=>(a:ℂ)*annularExp z
  let G : ℝ→ℂ := fun t=>1-q/E (s+(t:ℂ)*I)
  have hEne : ∀z:ℂ,E z≠0 := by
    intro z
    exact mul_ne_zero (by exact_mod_cast ha.ne') (exp_ne_zero _)
  have hGslit : ∀t:ℝ,G t∈slitPlane := by
    intro t
    have hE : a<‖E (s+(t:ℂ)*I)‖ := by
      simp only [E,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le,annular_exp_norm]
      simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
        mul_zero,zero_mul,sub_self,sub_zero,add_zero]
      have hp : 1<Real.exp (2*Real.pi*s.re) := Real.one_lt_exp_iff.mpr (by positivity)
      nlinarith
    have hn : ‖-q/E (s+(t:ℂ)*I)‖<1 := by
      rw [norm_div,norm_neg,div_lt_one (by linarith)]
      exact hq.trans hE
    simpa [G,sub_eq_add_neg,neg_div] using mem_slitPlane_of_norm_lt_one hn
  let L : ℝ→ℂ := fun t=>(Real.log a:ℂ)+2*(Real.pi:ℂ)*(s+(t:ℂ)*I)+Complex.log (G t)
  have hGc : Continuous G := by
    unfold G
    exact continuous_const.sub (continuous_const.div₀ (by unfold E annularExp; fun_prop) (fun t=>hEne _))
  have hlogc : Continuous (fun t:ℝ=>Complex.log (G t)) :=
    continuous_iff_continuousAt.mpr fun t=>(continuousAt_clog (hGslit t)).comp (hGc.continuousAt)
  refine ⟨L,⟨?_,?_,?_⟩⟩
  · exact (by fun_prop : Continuous (fun t:ℝ=>(Real.log a:ℂ)+2*(Real.pi:ℂ)*(s+(t:ℂ)*I))).continuousOn.add hlogc.continuousOn
  · intro t ht
    change exp ((Real.log a:ℂ)+2*(Real.pi:ℂ)*(s+(t:ℂ)*I)+log (G t))=E (s+(t:ℂ)*I)-q
    rw [exp_add,exp_add,←Complex.ofReal_exp,Real.exp_log ha,Complex.exp_log (slitPlane_ne_zero (hGslit t))]
    change E (s+(t:ℂ)*I)*(1-q/E (s+(t:ℂ)*I))=_
    field_simp [hEne]
  · have he : G 1=G 0 := by simp [G,E,annularExp_period]
    change (Real.log a:ℂ)+2*(Real.pi:ℂ)*(s+((1:ℝ):ℂ)*I)+log (G 1)=
      (Real.log a:ℂ)+2*(Real.pi:ℂ)*(s+((0:ℝ):ℂ)*I)+log (G 0)+(1:ℕ)*(2*(Real.pi:ℂ)*I)
    rw [he]
    push_cast
    ring

end GeneralMultibrot.ActualAnalyticRingEnds
