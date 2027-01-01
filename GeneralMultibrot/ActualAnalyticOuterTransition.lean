/-
The upper physical annular collar also has a true reflected analytic
coordinate, with the sign of its angular marking fixed by winding.
-/
module
public import GeneralMultibrot.ActualAnalyticRingEnds

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.AnnularMarking GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualAnnularAnalyticLift GeneralMultibrot.ActualAnalyticDiskRing
open GeneralMultibrot.ActualAnalyticRingEnds
open GeneralMultibrot.AnalyticStripReflectionBound GeneralMultibrot.AnalyticStripBoundaryMarking
noncomputable section
namespace GeneralMultibrot.ActualAnalyticOuterTransition
set_option maxHeartbeats 1000000

/-- Actual upper strip coordinate near the outer physical circle.
The input x∈(-b,0) is logarithmic radius inward from the circle.
The output Re lies in the actual annular source, and the imaginary
boundary parameter is strictly increasing with period-one and
nonzero derivative. -/
theorem actual_outer_transition {m R:ℂ→ℂ} {ρ h a:ℝ}
    (ha:0<a) (haρ:a<ρ)
    (hKa:m '' closedBall (0:ℂ) 1⊆ball 0 a)
    (D:DiskRingData m ρ h R) :
    ∃ b>0,∃ F:ℂ→ℂ,Continuous F ∧ DifferentiableOn ℂ F (stripBand (-b) b) ∧
      InjOn F (stripBand (-b) b) ∧
      MapsTo F (stripBand (-b) 0) (verticalStrip h) ∧
      (∀z∈stripBand (-b) 0,R (F z)=(ρ:ℂ)*annularExp z) ∧
      (∀t:ℝ,(F ((t:ℂ)*I)).re=h) ∧
      (∀t:ℝ,F (((t+1:ℝ):ℂ)*I)=F ((t:ℂ)*I)+I) ∧
      StrictMono (fun t:ℝ=>(F ((t:ℂ)*I)).im) ∧
      (∀t:ℝ,∃ A>0,HasDerivAt (fun s:ℝ=>(F ((s:ℂ)*I)).im) A t) ∧
      (∀z∈verticalStrip b,h<(F z).re) := by
  let b := Real.log (ρ/a)/(2*Real.pi)
  have hratio : 1<ρ/a := (one_lt_div ha).mpr haρ
  have hb : 0<b := div_pos (Real.log_pos hratio) (by positivity)
  have hbr : a*Real.exp (2*Real.pi*b)=ρ := by
    dsimp [b]
    rw [mul_div_cancel₀ _ (show 2*Real.pi≠0 by positivity),Real.exp_log (by linarith)]
    field_simp
  let E : ℂ→ℂ := fun z=>(a:ℂ)*annularExp z
  have hEd : DifferentiableOn ℂ E (verticalStrip b) :=
    (differentiableOn_const (a:ℂ)).mul (fun z _=>(annularExp_deriv z).differentiableAt.differentiableWithinAt)
  have hEbd : ∀z∈verticalStrip b,a<‖E z‖ ∧ ‖E z‖<ρ := by
    intro z hz
    have h1 := (annularExp_maps hz).1
    have h2 := (annularExp_maps hz).2
    have he : ‖E z‖=a*‖annularExp z‖ := by simp [E,Real.norm_of_nonneg ha.le]
    rw [he,←hbr]
    exact ⟨by nlinarith,mul_lt_mul_of_pos_left h2 ha⟩
  have hEm : MapsTo E (verticalStrip b) (ball (0:ℂ) ρ\m '' closedBall 0 1) := by
    intro z hz
    refine ⟨mem_ball_zero_iff.mpr (hEbd z hz).2,?_⟩
    intro he
    exact (not_lt_of_ge (hEbd z hz).1.le) (mem_ball_zero_iff.mp (hKa he))
  have hEp : ∀z∈verticalStrip b,E (z+I)=E z := by intro z _; simp [E,annularExp_period]
  have hEf : ∀z∈verticalStrip b,∀w∈verticalStrip b,E z=E w→∃n:ℤ,w=z+(n:ℂ)*I := by
    intro z hz w hw he
    exact annularExp_eq_imp_deck (mul_left_cancel₀ (show (a:ℂ)≠0 by exact_mod_cast ha.ne') he)
  have hq : m 0∈m '' closedBall (0:ℂ) 1 := mem_image_of_mem _ (by simp)
  have hRq : ∀z∈verticalStrip h,R z≠m 0 := fun z hz he=>(D.cover.maps hz).2 (he.symm ▸ hq)
  have hs : ((b/2:ℝ):ℂ)∈verticalStrip b := by
    change 0<((b/2:ℝ):ℂ).re ∧ ((b/2:ℝ):ℂ).re<b
    simpa using hb
  obtain ⟨L,hL⟩ := round_outer_winding ha (mem_ball_zero_iff.mp (hKa hq)) hs.1
  obtain ⟨T,hTd,hTi,hTm,hTE,hTp⟩ := actual_marked_annular_lift D.cover D.surj D.fibers hRq
    (D.winding _ hq) hEd hEm hEp hEf hs hL
  -- Coercivity at the outer boundary forces Re(T) uniformly to h.
  have htop : ∀ε>0,∃δ>0,∀z∈verticalStrip b,b-δ<z.re→h-(T z).re<ε := by
    intro ε hε
    obtain ⟨B,hB,hBound⟩ := radial_bound_away_from_top D haρ hKa hε
    have hcont : Continuous (fun x:ℝ=>a*Real.exp (2*Real.pi*x)) := by fun_prop
    have hnear : ∀ᶠ x:ℝ in 𝓝 b,B<a*Real.exp (2*Real.pi*x) :=
      hcont.continuousAt.eventually (Ioi_mem_nhds (by simpa [hbr] using hB))
    obtain ⟨δ,hδ,hδnear⟩ := Metric.mem_nhds_iff.mp hnear
    refine ⟨δ,hδ,?_⟩
    intro z hz hzb
    have hBall : z.re∈ball b δ := by
      rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hz.2)]
      linarith
    have hRad : B<a*Real.exp (2*Real.pi*z.re) := hδnear hBall
    have he : ‖E z‖=a*Real.exp (2*Real.pi*z.re) := by simp [E,Real.norm_of_nonneg ha.le,annular_exp_norm]
    rw [←he,←hTE z hz] at hRad
    by_contra! hn
    exact (not_lt_of_ge (hBound (T z) (hTm hz) (by linarith))) hRad
  let J : ℂ→ℂ := fun z=>(h:ℂ)-T ((b:ℂ)-z)
  have hsub : MapsTo (fun z:ℂ=>(b:ℂ)-z) (verticalStrip b) (verticalStrip b) := by
    intro z hz
    change 0<((b:ℂ)-z).re ∧ ((b:ℂ)-z).re<b
    simp; constructor <;> linarith [hz.1,hz.2]
  have hJd : DifferentiableOn ℂ J (verticalStrip b) := (differentiableOn_const (h:ℂ)).sub
    (hTd.comp ((differentiableOn_const (b:ℂ)).sub differentiableOn_id) hsub)
  have hJi : InjOn J (verticalStrip b) := by
    intro x hx y hy he
    have he' : T ((b:ℂ)-x)=T ((b:ℂ)-y) := by linear_combination -he
    exact sub_right_inj.mp (hTi (hsub hx) (hsub hy) he')
  have hJpos : ∀z∈verticalStrip b,0<(J z).re := by
    intro z hz
    have hT := hTm (hsub hz)
    simp [J]
    linarith [hT.2]
  have hJp : ∀z∈verticalStrip b,∀n:ℤ,J (z+(n:ℂ)*I)=J z+(n:ℂ)*I := by
    intro z hz n
    change (h:ℂ)-T ((b:ℂ)-(z+(n:ℂ)*I))=(h:ℂ)-T ((b:ℂ)-z)+(n:ℂ)*I
    rw [show (b:ℂ)-(z+(n:ℂ)*I)=(b:ℂ)-z+((-n:ℤ):ℂ)*I by push_cast; ring,
      hTp _ (hsub hz)]
    push_cast
    ring
  have hJlow : ∀ε>0,∃δ>0,∀z∈verticalStrip b,z.re<δ→(J z).re<ε := by
    intro ε hε
    obtain ⟨δ,hδ,hbelow⟩ := htop ε hε
    refine ⟨δ,hδ,?_⟩
    intro z hz hzδ
    have hineq := hbelow _ (hsub hz) (by simp; linarith)
    simpa [J] using hineq
  obtain ⟨G,hGc,hGd,hGe,hGi,hGa,hGp,hGmono,hGder,hGneg⟩ :=
    actual_angular_lift hb hJd hJp hJpos hJlow hJi
  let F : ℂ→ℂ := fun z=>(h:ℂ)-G (-z)
  have hneg : MapsTo (fun z:ℂ=>-z) (stripBand (-(b/2)) (b/2)) (stripBand (-b/2) (b/2)) := by
    intro z hz
    change -b/2<(-z).re ∧ (-z).re<b/2
    simp only [Complex.neg_re]
    exact ⟨by linarith [hz.2],by linarith [hz.1]⟩
  have hFd : DifferentiableOn ℂ F (stripBand (-(b/2)) (b/2)) :=
    (differentiableOn_const (h:ℂ)).sub (hGd.comp differentiableOn_id.neg hneg)
  have hFi : InjOn F (stripBand (-(b/2)) (b/2)) := by
    intro x hx y hy he
    have he' : G (-x)=G (-y) := by linear_combination -he
    exact neg_injective (hGi (hneg hx) (hneg hy) he')
  have hFform : ∀z∈stripBand (-(b/2)) 0,F z=T ((b:ℂ)+z) := by
    intro z hz
    have hz' : -z∈verticalStrip (b/2) := by
      change 0<(-z).re ∧ (-z).re<b/2
      simp only [Complex.neg_re]
      exact ⟨by linarith [hz.2],by linarith [hz.1]⟩
    change (h:ℂ)-G (-z)=_
    rw [hGe hz']
    simp [J,sub_eq_add_neg]
  have hzs : MapsTo (fun z:ℂ=>(b:ℂ)+z) (stripBand (-(b/2)) 0) (verticalStrip b) := by
    intro z hz
    change 0<((b:ℂ)+z).re ∧ ((b:ℂ)+z).re<b
    simp; constructor <;> linarith [hz.1,hz.2]
  have hFac : (a:ℂ)*annularExp (b:ℂ)=(ρ:ℂ) := by
    unfold annularExp
    rw [show (2*(Real.pi:ℂ))*(b:ℂ)=((2*Real.pi*b:ℝ):ℂ) by push_cast; ring,←Complex.ofReal_exp,←Complex.ofReal_mul,hbr]
  have hFmap : MapsTo F (stripBand (-(b/2)) 0) (verticalStrip h) := by
    intro z hz; rw [hFform z hz]; exact hTm (hzs hz)
  have hFphys : ∀z∈stripBand (-(b/2)) 0,R (F z)=(ρ:ℂ)*annularExp z := by
    intro z hz
    rw [hFform z hz,hTE _ (hzs hz)]
    change (a:ℂ)*annularExp ((b:ℂ)+z)=_
    rw [show annularExp ((b:ℂ)+z)=annularExp (b:ℂ)*annularExp z by unfold annularExp; rw [mul_add,exp_add]]
    rw [←mul_assoc,hFac]
  have hFang : ∀t:ℝ,(F ((t:ℂ)*I)).im=-(G (((-t:ℝ):ℂ)*I)).im := by
    intro t
    simp [F,neg_mul]
  have hFre : ∀t:ℝ,(F ((t:ℂ)*I)).re=h := by
    intro t
    have hg := congrArg Complex.re (hGa (-t))
    simp at hg
    simp [F,neg_mul,hg]
  have hFper : ∀t:ℝ,F (((t+1:ℝ):ℂ)*I)=F ((t:ℂ)*I)+I := by
    intro t
    have he := hGp (-(t+1))
    have harg : -(t+1)+1 = -t := by ring
    rw [harg] at he
    change (h:ℂ)-G (-(((t+1:ℝ):ℂ)*I))=(h:ℂ)-G (-((t:ℂ)*I))+I
    rw [←neg_mul,←neg_mul,←Complex.ofReal_neg,←Complex.ofReal_neg,he]
    ring
  have hFmono : StrictMono (fun t:ℝ=>(F ((t:ℂ)*I)).im) := by
    intro t s hts
    change (F ((t:ℂ)*I)).im<(F ((s:ℂ)*I)).im
    rw [hFang,hFang]
    exact neg_lt_neg (hGmono (show -s< -t by linarith))
  have hFder : ∀t:ℝ,∃ A>0,HasDerivAt (fun s:ℝ=>(F ((s:ℂ)*I)).im) A t := by
    intro t
    obtain ⟨A,hA,hdA⟩ := hGder (-t)
    have hd := (hdA.comp t (hasDerivAt_neg t)).neg
    have he : (fun s:ℝ=>(F ((s:ℂ)*I)).im)=-(fun s:ℝ=>(G (((-s:ℝ):ℂ)*I)).im) := funext hFang
    refine ⟨A,hA,?_⟩
    rw [he]
    simpa [Function.comp_def] using hd
  refine ⟨b/2,by linarith,F,by unfold F; fun_prop,hFd,hFi,hFmap,hFphys,hFre,hFper,hFmono,hFder,?_⟩

  intro z hz
  have hzneg : -z∈stripBand (-b/2) 0 := by
    change -b/2<(-z).re ∧ (-z).re<0
    simp only [Complex.neg_re]
    exact ⟨by linarith [hz.2],by linarith [hz.1]⟩
  have hh := hGneg _ hzneg
  simp [F]
  linarith

end GeneralMultibrot.ActualAnalyticOuterTransition
