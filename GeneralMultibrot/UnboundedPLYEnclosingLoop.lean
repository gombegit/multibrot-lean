/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 MLC/AnnulD.lean.
A physical simple enclosing loop can be marked in the full punctured
domain. The retraction is in its own physical Jordan disk, not merely
the unpunctured exterior of the continuum. -/
module
public import GeneralMultibrot.UnboundedPLYActualAnnulus
public import GeneralMultibrot.SchoenfliesChecked

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
namespace GeneralMultibrot.UnboundedPLYEnclosingLoop
open GeneralMultibrot.UnboundedPLYExterior
open GeneralMultibrot.UnboundedPLYLoopMetric (PwSmooth len FreeHtpy)
open GeneralMultibrot.UnboundedPLYActualAnnulus
open GeneralMultibrot.CanonicalWinding (wind wind_eq exists_log_path wind_const wind_far z0 z1)
open GeneralMultibrot.CanonicalDeckStrip (half exterior_log_increment)
set_option maxHeartbeats 1600000

lemma log_increment_int {M:ℂ→ℂ}
    (h:∀ s∈half,M (s+2*π*I)=M s+2*π*I)
    {ζ:ℂ} (hζ:ζ∈half) (n:ℤ) : M (ζ+n*(2*π*I))=M ζ+n*(2*π*I) := by
  have hm (n:ℤ):ζ+n*(2*π*I)∈half:=by simpa [half] using hζ
  induction n using Int.induction_on with
  | zero=>simp
  | succ n ih=>
    have e:=h _ (hm n)
    rw [ih] at e
    push_cast at e ⊢
    rw [show ζ+(n+1)*(2*π*I)=ζ+n*(2*π*I)+2*π*I by ring,e]
    ring
  | pred n ih=>
    have e:=h _ (hm (-n-1))
    push_cast at e ih ⊢
    rw [show ζ+(-n-1)*(2*π*I)+2*π*I=ζ+(-n)*(2*π*I) by ring,ih] at e
    linear_combination -e

/-- The logarithm of the true normalized exterior coordinate of any
closed physical loop has its exact physical winding increment. -/
lemma exterior_loop_log {K:Set ℂ} {φ Θ:ℂ→ℂ} (X:Ext K φ Θ)
    {J:ℝ→ℂ} (hc:ContinuousOn J (Icc 0 1)) (hcl:J 0=J 1)
    (hOff:∀ t∈Icc (0:ℝ) 1,J t∉K) {a:ℂ} (ha:a∈K) :
    ∃ L:ℝ→ℂ, ContinuousOn L (Icc 0 1) ∧
      (∀ t∈Icc (0:ℝ) 1,L t∈half ∧ φ (exp (L t))=J t) ∧
      L 1-L 0=2*π*I*wind J a := by
  have hC:ContinuousOn (Θ∘J) (Icc 0 1):=fun t ht=> (X.Θ_cont (hOff t ht)).comp_continuousWithinAt (hc t ht)
  obtain ⟨L,hLc,hLe⟩:=exists_log_path hC (q:=0) (fun t ht=>norm_pos_iff.mp (one_pos.trans (X.Θ_norm _ (hOff t ht))))
  simp only [Function.comp_apply,sub_zero] at hLe
  have hm:∀ t∈Icc (0:ℝ) 1,L t∈half:=fun t ht=>by
    have hn:=X.Θ_norm _ (hOff t ht)
    rw [←hLe t ht,Complex.norm_exp,Real.one_lt_exp_iff] at hn
    exact hn
  have hf:∀ t∈Icc (0:ℝ) 1,φ (exp (L t))=J t:=fun t ht=>by rw [hLe t ht,X.φ_Θ _ (hOff t ht)]
  obtain ⟨k,hk⟩:=exp_eq_exp_iff_exists_int.mp (show exp (L 1)=exp (L 0) by rw [hLe 1 z1,hLe 0 z0,hcl])
  obtain ⟨lam,hlam,hφ⟩:=X.toExteriorPair.phi_norm
  obtain ⟨M,hMd,hMe,hMp⟩:=exterior_log_increment X.φ_diff
    (a:=a) (fun z hz he=>X.φ_notMem z hz (he.symm ▸ ha)) hlam hφ
  have hW:=wind_eq (J:=J) (q:=a) (L:=fun t=>M (L t))
    (hMd.continuousOn.comp hLc hm) (fun t ht=>by rw [hMe _ (hm t ht),hf t ht])
  have hk':L 1=L 0+k*(2*π*I):=by linear_combination hk
  rw [hk',log_increment_int hMp (hm 0 z0) k] at hW
  refine ⟨L,hLc,fun t ht=>⟨hm t ht,hf t ht⟩,?_⟩
  rw [hk']
  linear_combination hW

/-- Radial retraction onto the closed unit disk. -/
def clamp (z:ℂ):ℂ:=z/(max 1 ‖z‖:ℝ)
lemma clamp_cont : Continuous clamp:=by
  unfold clamp
  exact continuous_id.div (continuous_ofReal.comp (continuous_const.max continuous_norm))
    (fun z=>ofReal_ne_zero.mpr (by positivity [le_max_left (1:ℝ) ‖z‖]))
lemma clamp_id {z:ℂ} (hz:‖z‖≤1):clamp z=z:=by simp [clamp,max_eq_left hz]
lemma clamp_norm (z:ℂ):‖clamp z‖≤1:=by
  have h:0<max 1 ‖z‖:=lt_max_of_lt_left one_pos
  rw [clamp,norm_div,norm_real,Real.norm_of_nonneg h.le,div_le_one h]
  exact le_max_right _ _
lemma clamp_circle {z:ℂ} (hz:1<‖z‖):‖clamp z‖=1:=by
  rw [clamp,max_eq_right hz.le,norm_div,norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (by linarith)]

/-- The winding inside a Jordan disk is nonzero if it is nonzero at
one interior mark. Its exterior winding is always zero. -/
lemma jordan_disk_sides {J:ℝ→ℂ} (hc:ContinuousOn J (Icc 0 1)) (hcl:J 0=J 1)
    {g:ℂ≃ₜℂ} (hg:g '' sphere 0 1=J '' Icc 0 1) :
    (∀ q,‖q‖≠1→∀ t∈Icc (0:ℝ) 1,J t≠g q) ∧
    (∀ q,1<‖q‖→wind J (g q)=0) ∧
    (∀ q r,‖q‖<1→‖r‖<1→wind J (g q)=wind J (g r)) := by
  have hoff:∀ q:ℂ,‖q‖≠1→∀ t∈Icc (0:ℝ) 1,J t≠g q:=fun q hq t ht he=>by
    obtain ⟨y,hy,hy'⟩:J t∈g '' sphere 0 1:=hg ▸ mem_image_of_mem J ht
    rw [he] at hy'
    rw [g.injective hy',mem_sphere_zero_iff_norm] at hy
    exact hq hy
  refine ⟨hoff,?_,fun q r hq hr=>?_⟩
  · have hc':IsPreconnected (g '' {w:ℂ|1<‖w‖}):=by
      have e:{w:ℂ|1<‖w‖}=exp '' {z:ℂ|0<z.re}:=by
        ext w;constructor
        · intro hw
          exact ⟨log w,by rw [mem_ofPred_eq,log_re];exact Real.log_pos hw,exp_log (norm_pos_iff.mp (one_pos.trans hw))⟩
        · rintro ⟨z,hz,rfl⟩;rw [mem_ofPred_eq,Complex.norm_exp,Real.one_lt_exp_iff];exact hz
      rw [e]
      exact ((convex_halfSpace_re_gt 0).isPreconnected.image _ continuous_exp.continuousOn).image _ g.continuous.continuousOn
    obtain ⟨B,hB⟩:=((isCompact_closedBall (0:ℂ) 1).image g.continuous).isBounded.exists_norm_le
    obtain ⟨B',hB'⟩:=(isCompact_Icc.image_of_continuousOn hc).isBounded.exists_norm_le
    let p:ℂ:=((|B|+|B'|+1:ℝ):ℂ)
    have hpn:‖p‖=|B|+|B'|+1:=by rw [show p=((|B|+|B'|+1:ℝ):ℂ) from rfl,norm_real,Real.norm_of_nonneg (by positivity)]
    have hp:1<‖g.symm p‖:=by
      by_contra! h
      have e:=hB _ (mem_image_of_mem g (by simpa using h: g.symm p∈closedBall (0:ℂ) 1))
      rw [g.apply_symm_apply,hpn] at e
      linarith [le_abs_self B,abs_nonneg B']
    have hz:wind J p=0:=wind_far hc hcl (fun t ht=>by
      have e:=hB' _ (mem_image_of_mem J ht)
      rw [hpn];linarith [le_abs_self B',abs_nonneg B])
    intro q hq
    rw [←hz]
    exact wind_const hc hcl hc' (by rintro _ ⟨v,hv,rfl⟩;exact hoff v (ne_of_gt hv))
      (mem_image_of_mem g hq) ⟨g.symm p,hp,g.apply_symm_apply p⟩
  · apply wind_const hc hcl ((convex_ball (0:ℂ) 1).isPreconnected.image _ g.continuous.continuousOn)
    · rintro _ ⟨v,hv,rfl⟩;exact hoff v (ne_of_lt (mem_ball_zero_iff.mp hv))
    · exact mem_image_of_mem g (mem_ball_zero_iff.mpr hq)
    · exact mem_image_of_mem g (mem_ball_zero_iff.mpr hr)

structure Enclosing (K E:Set ℂ) (J:ℝ→ℂ):Prop where
  cont : ContinuousOn J (Icc 0 1)
  closed : J 0=J 1
  inj : InjOn J (Ico 0 1)
  avoid : ∀ t∈Icc (0:ℝ) 1,J t∈(K∪E)ᶜ
  inside : ∀ x∈K,wind J x=1∨wind J x= -1
  outside : ∀ x∈E,wind J x=0

/-- A physical positively oriented simple enclosing loop represents the
positive free homotopy class of every sufficiently low exterior core,
even with all the actual postcritical punctures removed. -/
theorem positive_enclosing_marked {K E:Set ℂ} {φ Θ:ℂ→ℂ} (X:Ext K φ Θ)
    {J:ℝ→ℂ} (Jd:Enclosing K E J) {a:ℂ} (ha:a∈K)
    (hpos:wind J a=1) : MarkedLoop (K∪E)ᶜ φ J := by
  obtain ⟨g,hg⟩:=GeneralMultibrot.SchoenfliesChecked.schoenflies_checked J Jd.cont Jd.closed Jd.inj
  obtain ⟨hoff,hout,hin⟩:=jordan_disk_sides Jd.cont Jd.closed hg
  have hsphere (q:ℂ) (hq:‖q‖=1):g q∈(K∪E)ᶜ:=by
    obtain ⟨t,ht,he⟩:g q∈J '' Icc 0 1:=hg ▸ mem_image_of_mem g (mem_sphere_zero_iff_norm.mpr hq)
    rw [←he];exact Jd.avoid t ht
  have hK:K⊆g '' ball 0 1:=by
    intro x hx
    refine ⟨g.symm x,?_,g.apply_symm_apply x⟩
    rw [mem_ball_zero_iff]
    rcases lt_trichotomy ‖g.symm x‖ 1 with h|h|h
    · exact h
    · exact False.elim (hsphere _ h (Or.inl (by rwa [g.apply_symm_apply])))
    · have e:=hout _ h
      rw [g.apply_symm_apply] at e
      rcases Jd.inside x hx with h'|h' <;> rw [h'] at e <;> norm_num at e
  have ha':‖g.symm a‖<1:=by
    obtain ⟨q,hq,he⟩:=hK ha
    rw [←he,g.symm_apply_apply];exact mem_ball_zero_iff.mp hq
  have hclosedE:Disjoint (g '' closedBall 0 1) E:=by
    rw [Set.disjoint_left]
    rintro _ ⟨q,hq,rfl⟩ hqE
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hq) with h|h
    · exact hsphere _ h (Or.inr hqE)
    · have e:=hin q (g.symm a) h ha'
      rw [g.apply_symm_apply,hpos,Jd.outside _ hqE] at e
      exact zero_ne_one e
  let R:ℂ→ℂ:=fun z=>g (clamp (g.symm z))
  have hRc:Continuous R:=g.continuous.comp (clamp_cont.comp g.symm.continuous)
  have hRfix:∀ z∈g '' closedBall 0 1,R z=z:=by
    rintro _ ⟨q,hq,rfl⟩
    dsimp [R]
    rw [g.symm_apply_apply,clamp_id (mem_closedBall_zero_iff.mp hq)]
  have hRmap:MapsTo R Kᶜ (K∪E)ᶜ:=by
    intro z hz hbad
    have hr:R z∈g '' closedBall 0 1:=mem_image_of_mem g (mem_closedBall_zero_iff.mpr (clamp_norm _))
    rcases hbad with hk|he
    · rcases le_or_gt ‖g.symm z‖ 1 with h|h
      · have e:R z=z:=hRfix _ ⟨g.symm z,mem_closedBall_zero_iff.mpr h,g.apply_symm_apply z⟩
        exact hz (e ▸ hk)
      · exact hsphere _ (clamp_circle h) (Or.inl hk)
    · exact hclosedE.notMem_of_mem_left hr he
  have hJmap:∀ t∈Icc (0:ℝ) 1,J t∈g '' closedBall 0 1:=fun t ht=>
    image_mono sphere_subset_closedBall (hg ▸ mem_image_of_mem J ht)
  obtain ⟨L,hLc,hLm,hLe⟩:=exterior_loop_log X Jd.cont Jd.closed (fun t ht h=>Jd.avoid t ht (Or.inl h)) ha
  rw [hpos,mul_one] at hLe
  obtain ⟨ρ,hρ,hfar⟩:=X.far (g.isOpenMap _ isOpen_ball) hK
  refine ⟨ρ,hρ,fun r hr=>?_⟩
  let A:ℝ→ℂ:=fun t=>r+2*π*(t:ℂ)*I
  have hAm:∀ t:ℝ,A t∈half:=fun t=>by simpa [A,half] using hr.1
  have hAJ:∀ t:ℝ,φ (exp (A t))∈g '' ball 0 1:=fun t=>hfar _ (by simpa [A,Complex.norm_exp,Real.one_lt_exp_iff] using hr.1) (by simpa [A,Complex.norm_exp,Real.exp_lt_exp] using hr.2)
  let F:ℂ→ℂ:=fun z=>(1-z.re)*A z.im+z.re*L z.im
  have hFc:ContinuousOn F (Icc 0 1 ×ℂ Icc 0 1):=by
    have h1:ContinuousOn (fun z:ℂ=>L z.im) (Icc 0 1 ×ℂ Icc 0 1):=hLc.comp continuous_im.continuousOn (fun z hz=>hz.2)
    have h2:ContinuousOn (fun z:ℂ=>A z.im) (Icc 0 1 ×ℂ Icc 0 1):=by dsimp [A];fun_prop
    have h3:ContinuousOn (fun z:ℂ=>(z.re:ℂ)) (Icc 0 1 ×ℂ Icc 0 1):=by fun_prop
    exact ((continuousOn_const.sub h3).mul h2).add (h3.mul h1)
  have hFm:∀ z∈Icc 0 1 ×ℂ Icc 0 1,F z∈half:=by
    intro z hz
    have ha:=hAm z.im
    have hl:=(hLm z.im hz.2).1
    change 0<(F z).re
    have e:(F z).re=(1-z.re)*(A z.im).re+z.re*(L z.im).re:=by
      dsimp [F]
      rw [show (1-(z.re:ℂ):ℂ)=((1-z.re:ℝ):ℂ) by push_cast;ring]
      simp
    rw [e]
    change 0<(A z.im).re at ha
    change 0<(L z.im).re at hl
    rcases eq_or_lt_of_le hz.1.1 with h|h
    · rw [←h];simpa using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hz.1.2) ha.le) (mul_pos h hl)
  have hZ:∀ z∈Icc 0 1 ×ℂ Icc 0 1,1<‖exp (F z)‖:=fun z hz=>GeneralMultibrot.CanonicalDeckStrip.exp_half_exterior (hFm z hz)
  refine ⟨fun z=>R (φ (exp (F z))),hRc.comp_continuousOn (X.φ_diff.continuousOn.comp hFc.cexp hZ),
    fun z hz=>hRmap (X.φ_notMem _ (hZ z hz)),fun t ht=>?_,fun t ht=>?_,fun s hs=>?_⟩
  · have e:F ((t:ℂ)*I)=A t:=by simp [F]
    change R (φ (exp (F ((t:ℂ)*I))))=φ (exp (A t))
    rw [e,hRfix _ (image_mono ball_subset_closedBall (hAJ t))]
  · have e:F (1+(t:ℂ)*I)=L t:=by simp [F]
    change R (φ (exp (F (1+(t:ℂ)*I))))=J t
    rw [e,(hLm t ht).2,hRfix _ (hJmap t ht)]
  · have e:F ((s:ℂ)+I)=F s+2*π*I:=by
      have eL:L 1=L 0+2*π*I:=by linear_combination hLe
      simp [F,A,eL]
      ring
    change R (φ (exp (F ((s:ℂ)+I))))=R (φ (exp (F s)))
    rw [e,exp_add,exp_two_pi_mul_I,mul_one]

/-- Reversing the orientation preserves piecewise smoothness and the
actual hyperbolic length. -/
lemma reverse_smooth {J:ℝ→ℂ} (h:PwSmooth J):PwSmooth fun t=>J (1-t):=by
  classical
  obtain ⟨hc,T,hT⟩:=h
  have hm:MapsTo (fun t:ℝ=>1-t) (Icc 0 1) (Icc 0 1):=fun t ht=>⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨hc.comp (by fun_prop) hm,T.image (fun t=>1-t),fun a b ha hab hb hd=>?_⟩
  have hsub:Disjoint (Ioo (1-b) (1-a)) (T:Set ℝ):=by
    rw [Set.disjoint_left]
    intro s hs hst
    have hmem:1-s∈T.image (fun t:ℝ=>1-t):=Finset.mem_image.mpr ⟨s,hst,rfl⟩
    exact hd.notMem_of_mem_left (show 1-s∈Ioo a b from ⟨by linarith [hs.2],by linarith [hs.1]⟩) (by simpa using hmem)
  refine (hT (1-b) (1-a) (by linarith) (by linarith) (by linarith) hsub).comp (by fun_prop) ?_
  intro t ht
  exact ⟨by linarith [ht.2],by linarith [ht.1]⟩

lemma reverse_len (Y:Set ℂ) (J:ℝ→ℂ):len Y (fun t=>J (1-t))=len Y J:=by
  let g:ℝ→ℝ:=fun t=>1-t
  have hg:MeasurePreserving g volume volume:=volume.measurePreserving_sub_left 1
  have he:MeasurableEmbedding g:=((Homeomorph.subLeft (1:ℝ))).measurableEmbedding
  have hm:g ⁻¹' Icc 0 1=Icc 0 1:=by ext t;simp [g]
  have H:=hg.setLIntegral_comp_preimage_emb he (fun t=>ENNReal.ofReal (UnboundedCuspTheory.lam Y (J t)*‖deriv J t‖)) (Icc 0 1)
  rw [hm] at H
  simpa [len,g,deriv_comp_const_sub] using H

lemma reverse_wind {J:ℝ→ℂ} (hc:ContinuousOn J (Icc 0 1)) {a:ℂ}
    (hOff:∀ t∈Icc (0:ℝ) 1,J t≠a):wind (fun t=>J (1-t)) a= -wind J a:=by
  obtain ⟨L,hLc,hLe⟩:=exists_log_path hc hOff
  have hm:MapsTo (fun t:ℝ=>1-t) (Icc 0 1) (Icc 0 1):=fun t ht=>⟨by linarith [ht.2],by linarith [ht.1]⟩
  have h:=wind_eq (J:=fun t=>J (1-t)) (L:=fun t=>L (1-t))
    (hLc.comp (by fun_prop) hm) (fun t ht=>hLe _ (hm ht))
  have h₀:=wind_eq hLc hLe
  norm_num at h
  apply mul_left_cancel₀ two_pi_I_ne_zero
  linear_combination -h-h₀

/-- Either physical orientation of a simple enclosing piecewise-smooth
loop gives a true positively marked representative, with no cost in
actual hyperbolic length. -/
theorem enclosing_has_marked {K E:Set ℂ} {φ Θ:ℂ→ℂ} (X:Ext K φ Θ)
    (hKn:K.Nonempty) {J:ℝ→ℂ} (h:Enclosing K E J) (hS:PwSmooth J):
    ∃ γ:ℝ→ℂ,PwSmooth γ ∧ MarkedLoop (K∪E)ᶜ φ γ ∧ len (K∪E)ᶜ γ=len (K∪E)ᶜ J:=by
  obtain ⟨x,hx⟩:=hKn
  rcases h.inside x hx with h1|h1
  · exact ⟨J,hS,positive_enclosing_marked X h hx h1,rfl⟩
  · let γ:ℝ→ℂ:=fun t=>J (1-t)
    have hm:MapsTo (fun t:ℝ=>1-t) (Icc 0 1) (Icc 0 1):=fun t ht=>⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hOff:∀ z∈K∪E,∀ t∈Icc (0:ℝ) 1,J t≠z:=fun z hz t ht he=>h.avoid t ht (he.symm ▸ hz)
    have hj:Enclosing K E γ:=by
      refine ⟨h.cont.comp (by fun_prop) hm,by simpa [γ] using h.closed.symm,?_,fun t ht=>h.avoid _ (hm ht),
        fun z hz=>?_,fun z hz=>?_⟩
      · intro a ha b hb he
        rcases eq_or_lt_of_le ha.1 with ha0|ha0 <;> rcases eq_or_lt_of_le hb.1 with hb0|hb0
        · linarith
        · have e:J 0=J (1-b):=by simpa [γ,←ha0,←h.closed] using he
          have q:=h.inj (by norm_num: (0:ℝ)∈Ico 0 1) ⟨by linarith [hb.2],by linarith⟩ e
          linarith [hb.2]
        · have e:J (1-a)=J 0:=by simpa [γ,←hb0,←h.closed] using he
          have q:=h.inj ⟨by linarith [ha.2],by linarith⟩ (by norm_num:(0:ℝ)∈Ico 0 1) e
          linarith [ha.2]
        · have q:=h.inj ⟨by linarith [ha.2],by linarith⟩ ⟨by linarith [hb.2],by linarith⟩ he
          linarith
      · change wind (fun t=>J (1-t)) z=1∨wind (fun t=>J (1-t)) z= -1
        rw [reverse_wind h.cont (hOff z (Or.inl hz))]
        rcases h.inside z hz with h'|h' <;> simp [h']
      · change wind (fun t=>J (1-t)) z=0
        rw [reverse_wind h.cont (hOff z (Or.inr hz)),h.outside z hz,neg_zero]
    refine ⟨γ,reverse_smooth hS,positive_enclosing_marked X hj hx ?_,reverse_len _ _⟩
    change wind (fun t=>J (1-t)) x=1
    rw [reverse_wind h.cont (hOff x (Or.inl hx)),h1,neg_neg]

end GeneralMultibrot.UnboundedPLYEnclosingLoop
