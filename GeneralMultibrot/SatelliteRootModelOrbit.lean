/- Uniform root-model orbit comparison in the genuine degree-d rational model.
Uses Schwarz–Pick, exact imaginary-axis growth and summable square-coordinate divided differences. -/
module
public import GeneralMultibrot.SatelliteRootModelRemainderBound
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Polynomial Function
open scoped Real UpperHalfPlane
namespace GeneralMultibrot.SatelliteTwoCoords

theorem root_model_orbit {d:ℕ}(hd:2≤d)(b:ℝ) :
    ∃ W:ℝ,0<W ∧ ∀ ζ:ℍ,dist ζ UpperHalfPlane.I≤b→∀ j:ℕ,
      (rootHalfPlaneModel d)^[j] ζ∈Hp ∧
      ∃ y:ℝ,0<y ∧ (rootHalfPlaneModel d)^[j] I=y*I ∧
        1+2*(j:ℝ)≤y^2 ∧ ‖(rootHalfPlaneModel d)^[j] ζ-y*I‖≤W/y := by
  let G := rootHalfPlaneModel d
  have hd0:0<d:=by omega
  have hMaps : MapsTo G Hp Hp := rootHalfPlaneModel_maps hd0
  have hDiff : DifferentiableOn ℂ G Hp := rootHalfPlaneModel_diff hd0
  let y : ℕ→ℝ := fun j=>(axisStep d)^[j] 1
  have ystep : ∀ j,y (j+1)=axisStep d (y j) := fun j=>Function.iterate_succ_apply' _ _ _
  have hy : ∀ j,1≤y j := by
    intro j
    induction j with
    | zero => simp [y]
    | succ j ih => rw [ystep];exact ih.trans (axisStep_squares hd ih).1
  have hysq : ∀ j : ℕ,1+2*(j:ℝ)≤(y j)^2 := by
    intro j
    induction j with
    | zero => simp [y]
    | succ j ih =>
      have h:=(axisStep_squares hd (hy j)).2
      rw [ystep,Nat.cast_succ]
      linarith
  have hymono : Monotone y := monotone_nat_of_le_succ fun j=>by
    rw [ystep];exact (axisStep_squares hd (hy j)).1
  have haxis : ∀ j,G^[j] I=(y j:ℂ)*I := by
    intro j
    induction j with
    | zero => simp [y]
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih,ystep]
      exact rootHalfPlaneModel_axis hd0 (lt_of_lt_of_le zero_lt_one (hy j))
  obtain ⟨B,C,hB,hC,hrem⟩:=squareRemainder_divided_difference d
  let E := Real.exp b
  have hE : 0<E := Real.exp_pos _
  let D := C*E^2
  have hD : 0<D := by dsimp [D];positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt (max B (B*E^2))
  let M := (E^2+1)*(y J)^2
  have hM : 0<M := by
    dsimp [M]
    exact mul_pos (by positivity) (pow_pos (lt_of_lt_of_le zero_lt_one (hy J)) _)
  refine ⟨M*Real.exp (2*D),by positivity,?_⟩
  intro ζ hζ j
  have hb : 0≤b := dist_nonneg.trans hζ
  let s : ℕ→ℂ := fun j=>G^[j] ζ
  have hs : ∀ j,s j∈Hp := fun j=>(hMaps.iterate j) (coe_mem ζ)
  let w : ℕ→ℍ := fun j=>⟨s j,hs j⟩
  let v : ℕ→ℍ := fun j=>⟨(y j:ℂ)*I,by
    change 0<((y j:ℂ)*I).im
    simpa using (lt_of_lt_of_le zero_lt_one (hy j))⟩
  have hss : ∀ j,s (j+1)=G (s j) := fun j=>Function.iterate_succ_apply' _ _ _
  have hvco : ∀ j,(v j:ℂ)=(y j:ℂ)*I := fun _=>rfl
  have hwco : ∀ j,(w j:ℂ)=s j := fun _=>rfl
  have hdist : ∀ j,dist (w j) (v j)≤b := by
    intro j
    induction j with
    | zero =>
      have hw0:w 0=ζ:=by apply UpperHalfPlane.ext;simp [w,s]
      have hv0:v 0=UpperHalfPlane.I:=by apply UpperHalfPlane.ext;simp [v,y,UpperHalfPlane.coe_I]
      rwa [hw0,hv0]
    | succ j ih =>
      have hw : w (j+1)=⟨G (w j),hMaps (coe_mem (w j))⟩ := by
        apply UpperHalfPlane.ext
        exact hss j
      have hv : v (j+1)=⟨G (v j),hMaps (coe_mem (v j))⟩ := by
        apply UpperHalfPlane.ext
        change (y (j+1):ℂ)*I=G ((y j:ℂ)*I)
        rw [←haxis (j+1),←haxis j,Function.iterate_succ_apply']
      rw [hw,hv]
      exact (schwarz_pick hDiff hMaps (w j) (v j)).trans ih
  have hupper : ∀ j,‖s j‖≤E*y j := by
    intro j
    have h:=UpperHalfPlane.dist_coe_le (w j) (v j)
    rw [dist_eq_norm] at h
    change ‖s j-(y j:ℂ)*I‖≤((y j:ℂ)*I).im*(Real.exp (dist (w j) (v j))-1) at h
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,I_im,I_re,mul_one,mul_zero,add_zero] at h
    have hexp:Real.exp (dist (w j) (v j))≤E:=Real.exp_le_exp.2 (hdist j)
    calc
      ‖s j‖=‖(s j-(y j:ℂ)*I)+(y j:ℂ)*I‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ y j*(E-1)+y j := by
        rw [norm_mul,norm_I,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans (hy j)),mul_one]
        gcongr
        exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hexp _) (zero_le_one.trans (hy j)))
      _ = _ := by ring
  have hlower : ∀ j,y j/E≤‖s j‖ := by
    intro j
    have h:=UpperHalfPlane.im_div_exp_dist_le (v j) (w j)
    change ((y j:ℂ)*I).im/Real.exp (dist (v j) (w j))≤(s j).im at h
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,I_im,I_re,mul_one,mul_zero,add_zero,dist_comm (v j) (w j)] at h
    have hexp1:Real.exp (dist (w j) (v j))≤E:=Real.exp_le_exp.2 (hdist j)
    exact (div_le_div_of_nonneg_left (zero_le_one.trans (hy j)) (Real.exp_pos _) hexp1).trans
      (h.trans ((le_abs_self _).trans (abs_im_le_norm _)))
  have hsqlo : ∀ j : ℕ,((j:ℝ)+1)/E^2≤‖s j^2‖ := by
    intro j
    rw [norm_pow]
    have hj:(0:ℝ)≤j:=Nat.cast_nonneg j
    have h1:=pow_le_pow_left₀ (div_nonneg (zero_le_one.trans (hy j)) hE.le) (hlower j) 2
    rw [div_pow] at h1
    exact (div_le_div_of_nonneg_right (by linarith [hysq j]) (by positivity:E^2≥0)).trans h1
  have hsqhi : ∀ j,‖s j^2+(y j:ℂ)^2‖≤(E^2+1)*(y j)^2 := by
    intro j
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans (hy j))]
    have h:=pow_le_pow_left₀ (norm_nonneg _) (hupper j) 2
    rw [mul_pow] at h
    linarith
  have hlarge : ∀ j, J≤j→B≤‖s j^2‖ ∧ B≤‖(y j:ℂ)^2‖ := by
    intro j hj
    have hjR:(J:ℝ)≤j:=by exact_mod_cast hj
    have hJB:B<(J:ℝ):=(le_max_left _ _).trans_lt hJ
    have hJBE:B*E^2<(J:ℝ):=(le_max_right _ _).trans_lt hJ
    constructor
    · refine le_trans ?_ (hsqlo j)
      rw [le_div_iff₀ (by positivity:E^2>0)]
      linarith
    · rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans (hy j))]
      linarith [hysq j]
  have hrec : ∀ j, J≤j→‖s (j+1)^2+(y (j+1):ℂ)^2‖≤
      ‖s j^2+(y j:ℂ)^2‖*(1+D/((j:ℝ)+1)^2) := by
    intro j hj
    have hs0:(s j).im≠0:=ne_of_gt (hs j)
    have hy0:(((y j:ℂ)*I)).im≠0:=by simpa using (lt_of_lt_of_le zero_lt_one (hy j)).ne'
    have hq:=rootHalfPlaneModel_square hd0 hs0
    have hp:=rootHalfPlaneModel_square hd0 hy0
    have e : ((y j:ℂ)*I)^2=-(y j:ℂ)^2 := by rw [mul_pow,I_sq];ring
    have e' : ((y (j+1):ℂ)*I)^2=-(y (j+1):ℂ)^2 := by rw [mul_pow,I_sq];ring
    have hstep : G ((y j:ℂ)*I)=(y (j+1):ℂ)*I := by rw [←haxis j,←haxis (j+1),Function.iterate_succ_apply']
    change G (s j)^2=_ at hq
    change G ((y j:ℂ)*I)^2=_ at hp
    rw [←hss] at hq
    rw [hstep,e,e'] at hp
    have hsum : s (j+1)^2+(y (j+1):ℂ)^2=
      (s j^2+(y j:ℂ)^2)+(squareRemainder d (s j^2)-squareRemainder d (-(y j:ℂ)^2)) := by
      rw [hq]
      linear_combination -hp
    have hh:=hlarge j hj
    have hpB:B≤‖-(y j:ℂ)^2‖:=by simpa [norm_neg] using hh.2
    have hr:=hrem _ _ hh.1 hpB
    rw [sub_neg_eq_add,norm_neg] at hr
    have hn : ‖(y j:ℂ)^2‖=(y j)^2 := by
      rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans (hy j))]
    rw [hn] at hr
    have hprod:((j:ℝ)+1)^2/E^2≤‖s j^2‖*(y j)^2:=by
      calc
        _ = (((j:ℝ)+1)/E^2)*((j:ℝ)+1) := by ring
        _ ≤ _ := mul_le_mul (hsqlo j) (by linarith [hysq j]) (by positivity) (norm_nonneg _)
    have hbound : C*‖s j^2+(y j:ℂ)^2‖/(‖s j^2‖*(y j)^2)≤
      D/((j:ℝ)+1)^2*‖s j^2+(y j:ℂ)^2‖ := by
      calc
        _ ≤ C*‖s j^2+(y j:ℂ)^2‖/(((j:ℝ)+1)^2/E^2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
        _ = _ := by
          dsimp [D]
          field_simp [hE.ne',show (j:ℝ)+1≠0 by positivity]
          <;> ring
    rw [hsum]
    refine (norm_add_le _ _).trans ?_
    linarith [hr.trans hbound]
  have hglobal : ∀ j,‖s j^2+(y j:ℂ)^2‖≤M*Real.exp (2*D-2*D/((j:ℝ)+1)) := by
    intro j
    induction j with
    | zero =>
      refine (hsqhi 0).trans ?_
      dsimp [M]
      simp only [Nat.cast_zero,zero_add,div_one,sub_self,Real.exp_zero,mul_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (hy 0)) (hymono (Nat.zero_le J)) 2) (by positivity)
    | succ j ih =>
      by_cases hj:J≤j
      · refine (hrec j hj).trans ?_
        have hfactor : 1+D/((j:ℝ)+1)^2 ≤
          Real.exp (2*D/((j:ℝ)+1)-2*D/((j:ℝ)+2)) := by
          have hbase : 1+D/((j:ℝ)+1)^2≤Real.exp (D/((j:ℝ)+1)^2) := by
            have hh := Real.add_one_le_exp (D/((j:ℝ)+1)^2)
            linarith
          refine hbase.trans (Real.exp_le_exp.2 ?_)
          have he : 2*D/((j:ℝ)+1)-2*D/((j:ℝ)+2)=2*D/(((j:ℝ)+1)*((j:ℝ)+2)) := by field_simp;ring
          rw [he,div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Nat.cast_nonneg (α:=ℝ) j,mul_nonneg hD.le (Nat.cast_nonneg (α:=ℝ) j)]
        calc
          _ ≤ (M*Real.exp (2*D-2*D/((j:ℝ)+1)))*
              Real.exp (2*D/((j:ℝ)+1)-2*D/((j:ℝ)+2)) :=
            mul_le_mul ih hfactor (by positivity) (by positivity)
          _ = _ := by rw [Nat.cast_succ,mul_assoc,←Real.exp_add];congr 2;ring
      · have hle:j+1≤J:=by omega
        refine (hsqhi _).trans ?_
        have hM' : (E^2+1)*(y (j+1))^2≤M := by
          dsimp [M]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (hy (j+1))) (hymono hle) 2) (by positivity)
        refine hM'.trans ?_
        apply le_mul_of_one_le_right hM.le
        apply Real.one_le_exp
        have hden:1≤((j+1:ℕ):ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) (j+1)]
        have h : 2*D/(((j+1:ℕ):ℝ)+1)≤2*D:=div_le_self (by positivity) hden
        linarith
  refine ⟨hs j,y j,lt_of_lt_of_le zero_lt_one (hy j),haxis j,hysq j,?_⟩
  have hNorm : y j≤‖s j+(y j:ℂ)*I‖ := by
    have hh:=(le_abs_self ((s j+(y j:ℂ)*I).im)).trans (abs_im_le_norm _)
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,I_im,I_re,mul_one,mul_zero,add_zero] at hh
    have hpos:0<(s j).im:=hs j
    linarith
  rw [le_div_iff₀ (lt_of_lt_of_le zero_lt_one (hy j))]
  calc
    _ ≤ ‖s j-(y j:ℂ)*I‖*‖s j+(y j:ℂ)*I‖:=mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)
    _ = ‖s j^2+(y j:ℂ)^2‖ := by rw [←norm_mul];congr 1;linear_combination -(y j:ℂ)^2*I_sq
    _ ≤ M*Real.exp (2*D) := by
      refine (hglobal j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM.le)
      have hh : 0≤2*D/((j:ℝ)+1) := by positivity
      linarith

end GeneralMultibrot.SatelliteTwoCoords
