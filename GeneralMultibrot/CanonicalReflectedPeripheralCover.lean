/-
Private general-degree Multibrot. Real ideal-boundary extension of
the actual holomorphic cover-induced universal lift. The true
positive deck e is normalized before applying the checked analytic
reflection theorem. This is the noncritical/critical peripheral
endpoint sliding map used in AL 6.4, without LC of either boundary.
-/
module
public import GeneralMultibrot.CanonicalActualPeripheralCoverLift
public import GeneralMultibrot.AnalyticStripBoundaryMarking
public import GeneralMultibrot.CanonicalOrdinaryReflection

@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.AnalyticStripBoundaryMarking
open GeneralMultibrot.AnalyticStripReflectionBound (stripBand)
set_option maxHeartbeats 1800000

/-- Normalized real endpoint map of a true degree-e peripheral lift.
Both deck scale and physical marked side order are kept. -/
theorem actual_reflected_peripheral_boundary {h k : ℝ} (hh : 0<h)
    {T : ℂ→ℂ} {e : ℤ} (he : 0<e) (Td : DifferentiableOn ℂ T (S h))
    (Tm : MapsTo T (S h) (S k)) (Ti : InjOn T (S h))
    (Tp : ∀ z∈S h,T (z+1)=T z+e)
    (Tlow : ∀ ε>0,∃ δ>0,∀ z∈S h,z.im<δ→(T z).im<ε) :
    ∃ G : ℂ→ℂ,∃ b : ℝ→ℝ,
      Continuous G∧DifferentiableOn ℂ G (idealBand (h/2))∧InjOn G (idealBand (h/2))∧
      EqOn G T (S (h/2))∧
      (∀ z∈idealBand (h/2),z.im<0→(G z).im<0)∧
      Continuous b∧StrictMono b∧(∀ x,b (x+1)=b x+(e:ℝ))∧
      (∀ x : ℝ,G (x:ℂ)=(b x:ℂ))∧
      (∀ x : ℝ,Tendsto T (𝓝[S h] (x:ℂ)) (𝓝 (b x:ℂ))) := by
  have her : (0:ℝ)<e := by exact_mod_cast he
  have hec : (e:ℂ)≠0 := by exact_mod_cast he.ne'
  have hInt : ∀ z∈S h,∀ n:ℤ,T (z+n)=T z+(n:ℂ)*e := by
    intro z hz n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h := Tp (z+n) (CanonicalIdeal.add_mem hz n)
      push_cast at ih h ⊢
      rw [show z+((n:ℂ)+1)=z+(n:ℂ)+1 by ring,h,ih]
      ring
    | pred n ih =>
      have h := Tp (z+(-n-1:ℤ)) (CanonicalIdeal.add_mem hz (-n-1))
      push_cast at ih h ⊢
      rw [show z+(-(n:ℂ)-1)+1=z+(-(n:ℂ)) by ring,ih] at h
      linear_combination -h
  let f : ℂ→ℂ := fun z=>-I*T (I*z)/(e:ℂ)
  have hMap : MapsTo (fun z=>I*z) (verticalStrip h) (S h) := by
    intro z hz;simpa [verticalStrip,S] using hz
  have fd : DifferentiableOn ℂ f (verticalStrip h) :=
    ((Td.comp (by fun_prop) hMap).const_mul _).div_const _
  have fp : ∀ z∈verticalStrip h,∀ n:ℤ,f (z+(n:ℂ)*I)=f z+(n:ℂ)*I := by
    intro z hz n
    dsimp [f]
    have h := hInt (I*z) (hMap hz) (-n)
    push_cast at h
    rw [show I*(z+(n:ℂ)*I)=I*z+(-(n:ℂ)) by linear_combination (n:ℂ)*I_sq,h]
    field_simp
    ring
  have fpos : ∀ z∈verticalStrip h,0<(f z).re := by
    intro z hz
    dsimp [f]
    have h := (Tm (hMap hz)).1
    rw [show (e:ℂ)=((e:ℝ):ℂ) by push_cast; rfl]
    rw [div_ofReal_re]
    simpa using div_pos h her
  have flow : ∀ ε>0,∃ δ>0,∀ z∈verticalStrip h,z.re<δ→(f z).re<ε := by
    intro ε hε
    obtain ⟨δ,hδ,hLow⟩ := Tlow ((e:ℝ)*ε) (mul_pos her hε)
    refine ⟨δ,hδ,?_⟩
    intro z hz hδz
    dsimp [f]
    rw [show (e:ℂ)=((e:ℝ):ℂ) by push_cast; rfl,div_ofReal_re,div_lt_iff₀ her]
    simpa [mul_comm] using hLow _ (hMap hz) (by simpa using hδz)
  have fi : InjOn f (verticalStrip h) := by
    intro x hx y hy heq
    have h := (div_left_inj' hec).mp heq
    have hEq : T (I*x)=T (I*y) := mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) h
    exact mul_left_cancel₀ I_ne_zero (Ti (hMap hx) (hMap hy) hEq)
  obtain ⟨E,Ec,Ed,Eeq,Ei,Eaxis,Eper,Emono,_,Eneg⟩ :=
    actual_angular_lift hh fd fp fpos flow fi
  let G : ℂ→ℂ := fun z=>(e:ℂ)*I*E (-I*z)
  let b : ℝ→ℝ := fun x=>-(e:ℝ)*(E ((-x:ℂ)*I)).im
  have Gc : Continuous G := continuous_const.mul (Ec.comp (by fun_prop))
  have hBand : MapsTo (fun z=>-I*z) (idealBand (h/2)) (stripBand (-h/2) (h/2)) := by
    intro z hz
    simpa [idealBand,stripBand,neg_div] using hz
  have Gd : DifferentiableOn ℂ G (idealBand (h/2)) :=
    (Ed.comp (by fun_prop) hBand).const_mul _
  have Gi : InjOn G (idealBand (h/2)) := by
    intro z hz w hw heq
    exact mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero)
      (Ei (hBand hz) (hBand hw) (mul_left_cancel₀ (mul_ne_zero hec I_ne_zero) heq))
  have GE : EqOn G T (S (h/2)) := by
    intro z hz
    have h : -I*z∈verticalStrip (h/2) := by simpa [verticalStrip,S] using hz
    dsimp [G]
    rw [Eeq h]
    dsimp [f]
    rw [show I*(-I*z)=z by linear_combination -z*I_sq]
    have hmul : (e:ℂ)*I*(-I*T z)=T z*e := by
      calc _ = -(e:ℂ)*I^2*T z := by ring
        _ = _ := by rw [I_sq];ring
    rw [←mul_div_assoc,hmul,mul_div_cancel_right₀ _ hec]
  have Gneg : ∀ z∈idealBand (h/2),z.im<0→(G z).im<0 := by
    intro z hz hzi
    have hs : -I*z∈stripBand (-h/2) 0 := by
      have h := hBand hz
      exact ⟨h.1,by simpa using hzi⟩
    have hN := Eneg _ hs
    dsimp [G]
    rw [show (e:ℂ)=((e:ℝ):ℂ) by push_cast; rfl]
    simp [mul_im,mul_re]
    exact mul_neg_of_pos_of_neg her (by simpa [neg_mul] using hN)
  have bc : Continuous b := continuous_const.mul (continuous_im.comp (Ec.comp (by fun_prop)))
  have bm : StrictMono b := by
    intro x y hxy
    apply mul_lt_mul_of_neg_left _ (neg_neg_of_pos her)
    simpa only [ofReal_neg] using Emono (show -y< -x by linarith)
  have bper : ∀ x,b (x+1)=b x+(e:ℝ) := by
    intro x
    have h := Eper (-(x+1))
    rw [show -(x+1)+1=-x by ring] at h
    have hi := congrArg Complex.im h
    simp only [add_im,I_im] at hi
    dsimp [b]
    push_cast at hi ⊢
    nlinarith
  have Gax : ∀ x : ℝ,G (x:ℂ)=(b x:ℂ) := by
    intro x
    dsimp [G,b]
    have hAxis : E ((-(x:ℂ))*I)=(((E ((-(x:ℂ))*I)).im:ℝ):ℂ)*I := by
      simpa only [ofReal_neg] using Eaxis (-x)
    rw [show -I*(x:ℂ)=(-(x:ℂ))*I by ring]
    conv_lhs => rw [hAxis]
    push_cast
    linear_combination (e:ℂ)*(((E ((-(x:ℂ))*I)).im:ℝ):ℂ)*I_sq
  have hlim : ∀ x : ℝ,Tendsto T (𝓝[S h] (x:ℂ)) (𝓝 (b x:ℂ)) := by
    intro x
    have hTendsto : Tendsto G (𝓝[S h] (x:ℂ)) (𝓝 (G (x:ℂ))) :=
      Gc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [Gax] at hTendsto
    refine hTendsto.congr' ?_
    have hSmallBound : (x:ℂ).im<h/2 := by simpa using half_pos hh
    have hsmall : ∀ᶠ z : ℂ in 𝓝[S h] (x:ℂ),z.im<h/2 :=
      ((continuous_im.tendsto (x:ℂ)).eventually (gt_mem_nhds hSmallBound)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hsmall] with z hz hzi
    exact GE ⟨hz.1,hzi⟩
  exact ⟨G,b,Gc,Gd,Gi,GE,Gneg,bc,bm,bper,Gax,hlim⟩

end GeneralMultibrot.CanonicalFullContinuum
