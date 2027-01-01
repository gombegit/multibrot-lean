/- Degree-neutral bounded-class ring path around a literal round
hole. Jn step/segment adapted from Kaarel Kurik, pinned MLC/PtZU.lean
(Apache-2.0); use the genuine disk path bound, not merely projected
endpoint distance. New inverse-quarter proof gives the tight radial
comparison near the marked center. -/
module
public import GeneralMultibrot.ActualPhaseAB10PieceBundle
public import GeneralMultibrot.UnboundedKoebeGrowth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedNoWinding (cat cat_zero cat_one cat_cont)
open GeneralMultibrot.ActualB10BoundedPathClass
namespace GeneralMultibrot.ActualB10RoundHolePath
set_option maxHeartbeats 4000000
/-- `a`, `b` are joined in `O` by a path of bounded class -/
def Jn (O : Set ℂ) (L : ℝ) (a b : ℂ) : Prop := ∃ g, Pth O a b g ∧ Bp O L g

section
variable {O U : Set ℂ} {L L' : ℝ} {a b d : ℂ} {F : ℂ → ℂ}

lemma Jn.le (h : Jn O L a b) (hL : L ≤ L') : Jn O L' a b := by obtain ⟨g, h1, h2⟩ := h; exact ⟨g, h1, h2.le hL⟩
lemma Jn.trans (h : Jn O L a b) (h' : Jn O L' b d) : Jn O (L + L') a d := by
  obtain ⟨g, ⟨h1, h2, h3, h4⟩, h5⟩ := h; obtain ⟨g', ⟨h1', h2', h3', h4'⟩, h5'⟩ := h'
  exact ⟨cat g g', ⟨cat_cont h1 h1' (h4.trans h3'.symm), cat_maps h2 h2', by rw [cat_zero, h3], by rw [cat_one, h4']⟩, h5.cat h5' (h4.trans h3'.symm)⟩
lemma jn_refl (ha : a ∈ O) : Jn O 0 a a := by
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  exact ⟨fun _ => a, ⟨continuousOn_const, fun _ _ => ha, rfl, rfl⟩, bp_map (L := 0) (G := fun _ => a) (g := fun _ => (0 : ℂ)) (differentiableOn_const _) (fun _ _ => ha) continuousOn_const (fun _ _ => b0) (by rw [dd_self])⟩

/-- a short step -/
lemma jn_step (hF : DifferentiableOn ℂ F U) (hm : MapsTo F U O) {ε : ℝ} (hε : 0 < ε) {u w : ℂ} (hw : ball w ε ⊆ U) (h : ‖u - w‖ ≤ ε / 2) : Jn O (Real.log 3) (F w) (F u) := by
  have ec : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε.ne'
  have mp : MapsTo (fun z : ℂ => w + ε * z) (ball 0 1) U := fun z hz => hw (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hε.le]
    have := mem_ball1.1 hz; nlinarith)
  have nx : ‖(u - w) / ε‖ ≤ 1 / 2 := by rw [norm_div, norm_real, Real.norm_of_nonneg hε.le, div_le_iff₀ hε]; linarith
  have ng : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * ((u - w) / ε) ∈ ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball1, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [ht.1, ht.2, norm_nonneg ((u - w) / ε)]
  have hG : DifferentiableOn ℂ (fun z : ℂ => F (w + ε * z)) (ball 0 1) := hF.comp (by fun_prop) mp
  have hb := bp_map (L := Real.log 3) (O := O) (G := fun z => F (w + ε * z)) (g := fun t : ℝ => (t : ℂ) * ((u - w) / ε)) hG (fun z hz => hm (mp hz)) (by fun_prop) ng (by
    have h1 : ‖(u - w) / ε‖ < 1 := by linarith
    rw [ofReal_zero, zero_mul, ofReal_one, one_mul, ← Real.exp_le_exp, exp_dd_zero h1, Pick.E, Real.exp_log (by norm_num), div_le_iff₀ (by linarith)]; linarith)
  refine ⟨_, ⟨hb.1, hb.2.1, ?_, ?_⟩, hb⟩
  · simp
  · simp only [Function.comp, ofReal_one, one_mul]; rw [mul_div_cancel₀ _ ec, add_sub_cancel]

/-- **images of segments** -/
theorem jn_seg (hF : DifferentiableOn ℂ F U) (hm : MapsTo F U O) {ε : ℝ} (hε : 0 < ε) {W : Set ℂ} (hW : Convex ℝ W) (hU : ∀ w ∈ W, ball w ε ⊆ U) {u : ℂ} (hu : u ∈ W) (k : ℕ) : ∀ v ∈ W, ‖v - u‖ ≤ k * (ε / 2) → Jn O (k * Real.log 3) (F u) (F v) := by
  induction k with
  | zero =>
    intro v hv h
    rw [Nat.cast_zero, zero_mul] at h
    rw [show v = u from sub_eq_zero.1 (norm_le_zero_iff.1 h), Nat.cast_zero, zero_mul]
    exact jn_refl (hm (hU u hu (mem_ball_self hε)))
  | succ k ih =>
    intro v hv h
    have k0 : (0 : ℝ) < k + 1 := by positivity
    push_cast at h
    set x : ℂ := u + ((k / (k + 1) : ℝ) : ℂ) * (v - u) with hx
    have q0 : (0 : ℝ) ≤ k / (k + 1) := by positivity
    have q1 : (k : ℝ) / (k + 1) ≤ 1 := (div_le_one k0).2 (by linarith)
    have xW : x ∈ W := by
      have := hW hu hv (sub_nonneg.2 q1) q0 (by ring)
      convert this using 1
      simp only [hx, Complex.real_smul]; push_cast; ring
    have e1 : ‖x - u‖ ≤ k * (ε / 2) := by
      rw [hx, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg q0, div_mul_eq_mul_div, div_le_iff₀ k0]
      calc (k : ℝ) * ‖v - u‖ ≤ k * ((k + 1) * (ε / 2)) := by gcongr
        _ = _ := by ring
    have e2 : ‖v - x‖ ≤ ε / 2 := by
      have e : v - x = ((1 / (k + 1) : ℝ) : ℂ) * (v - u) := by
        have : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k0.ne'
        rw [hx]; push_cast; field_simp; ring
      rw [e, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ k0]; exact h
    exact ((ih x xW e1).trans (jn_step hF hm hε (hU x xW) e2)).le (by push_cast; linarith)

end


/-- The inverse disk chart has the literal reciprocal derivative. -/
lemma disk_inverse_deriv_norm {U:Set ℂ}{a:ℂ}(hU:IsOpen U)(ha:a∈U)
    (D:DiskCoordinates U a):‖deriv D.ψ a‖=1/‖deriv D.φ 0‖:=by
  have hφ:HasDerivAt D.φ (deriv D.φ 0) 0:=(D.φd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hψ:HasDerivAt D.ψ (deriv D.ψ a) (D.φ 0):=D.φ0.symm ▸ (D.ψd.differentiableAt (hU.mem_nhds ha)).hasDerivAt
  have hh:=hψ.comp 0 hφ
  have he:(fun w=>D.ψ (D.φ w))=ᶠ[𝓝 (0:ℂ)] id:=(isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono D.right
  have hprod:deriv D.ψ a * deriv D.φ 0=1:=hh.unique ((hasDerivAt_id _).congr_of_eventuallyEq he)
  have hn:=congrArg norm hprod
  rw [norm_mul,norm_one] at hn
  have hne:‖deriv D.φ 0‖≠0:=fun he=>by rw [he,mul_zero] at hn;norm_num at hn
  exact (eq_div_iff hne).2 hn

/-- A uniform bounded-class path joining points outside radius ρ
in a compact normalized disk, avoiding the literal smaller ball
ρ/r in physical coordinates. This is not a merely homotopic
endpoint choice. -/
theorem actual_jn_round_hole {r R₁:ℝ}(hr:1<r)(h0:0<R₁)(hR:R₁<1):
    ∃ δ₁:ℝ,0<δ₁∧∀δ₀:ℝ,0<δ₀→∃L≥(0:ℝ),
      ∀{U:Set ℂ}{a:ℂ}(hU:IsOpen U)(ha:a∈U)(D:DiskCoordinates U a)(O:Set ℂ)
        (ρ:ℝ),δ₀*‖deriv D.φ 0‖≤ρ→ρ≤δ₁*‖deriv D.φ 0‖→
        (∀w,‖w‖<1→ρ/r<‖D.φ w-a‖→D.φ w∈O)→
        ∀w₀ w₁,‖w₀‖≤R₁→‖w₁‖≤R₁→ρ≤‖D.φ w₀-a‖→ρ≤‖D.φ w₁-a‖→
        Jn O L (D.φ w₀) (D.φ w₁):=by
  obtain ⟨θ,θ1,hθ⟩:∃θ:ℝ,1<θ∧θ^4=r:=
    ⟨r^(1/4:ℝ),Real.one_lt_rpow hr (by norm_num),by rw[←Real.rpow_natCast,←Real.rpow_mul (by linarith)];norm_num⟩
  have θ0:0<θ:=zero_lt_one.trans θ1
  have it:θ⁻¹<1:=inv_lt_one_of_one_lt₀ θ1
  have it0:0<θ⁻¹:=inv_pos.2 θ0
  have i1:θ⁻¹*θ=1:=inv_mul_cancel₀ θ0.ne'
  let s:ℝ:=(1-θ⁻¹)/8
  have hs:0<s:=by dsimp[s];linarith
  have hs1:s<1/8:=by dsimp[s];linarith
  refine ⟨s,hs,fun δ₀ d0=>?_⟩
  let ε:=min (Real.log θ) (-Real.log R₁)
  have hε:0<ε:=lt_min (Real.log_pos θ1) (neg_pos.2 (Real.log_neg h0 hR))
  have e1:ε≤Real.log θ:=min_le_left _ _
  have e2:ε≤-Real.log R₁:=min_le_right _ _
  obtain ⟨k,hk⟩:=exists_nat_ge ((3*Real.log θ-Real.log δ₀+2*π)/(ε/2))
  rw[div_le_iff₀ (half_pos hε)] at hk
  refine ⟨k*Real.log 3,by positivity,?_⟩
  intro U a hU ha D O ρ hρ hρ' hO w₀ w₁ n0 n1 f0 f1
  let q:=‖deriv D.φ 0‖
  have q0:0<q:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball D.φd D.φb.injOn (mem_ball_self one_pos))
  let δ:=ρ/q
  have eρ:ρ=q*δ:=by dsimp[δ];field_simp
  have δ1:δ₀≤δ:=by rw[eρ,mul_comm q] at hρ;exact le_of_mul_le_mul_right hρ q0
  have δ2:δ≤s:=by rw[eρ,mul_comm q] at hρ';exact le_of_mul_le_mul_right hρ' q0
  have δ0:0<δ:=d0.trans_le δ1
  have hSq(v:ℝ)(hv:0≤v)(hv':v≤4*s):θ⁻¹≤(1-v)^2:=by
    have H:2*v≤1-θ⁻¹:=by dsimp[s] at hv';linarith
    nlinarith
  have hSqBound(v:ℝ)(hv:0≤v)(hv':v≤4*s):1/(1-v)^2≤θ:=by
    have hV:v<1:=by linarith
    apply (div_le_iff₀ (sq_pos_of_pos (sub_pos.2 hV))).2
    have H:=mul_le_mul_of_nonneg_right (hSq v hv hv') θ0.le
    rwa[i1,mul_comm] at H
  -- Koebe upper growth puts the exterior points beyond the lower disk radius.
  have big:∀w,‖w‖<1→ρ≤‖D.φ w-a‖→δ/θ≤‖w‖:=by
    intro w hw hh
    by_contra! hbad
    have hd:δ/θ≤δ:=div_le_self δ0.le θ1.le
    have hn:‖w‖≤4*s:=by linarith
    have hB:=UnboundedKoebeGrowth.growth D.φd D.φb.injOn hw
    rw[D.φ0] at hB
    change ‖D.φ w-a‖≤q*‖w‖/(1-‖w‖)^2 at hB
    have hU':‖D.φ w-a‖≤q*‖w‖*θ:=hB.trans (by
      rw[div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (hSqBound ‖w‖ (norm_nonneg _) hn) (by positivity))
    rw[lt_div_iff₀ θ0] at hbad
    nlinarith [mul_lt_mul_of_pos_left hbad q0,eρ,hh]
  -- The inverse is genuinely defined on the Koebe quarter ball.
  let F:=fun v:ℂ=>D.ψ (a+((q/4:ℝ):ℂ)*v)
  have q4:0<q/4:=by positivity
  have hBq:ball a (q/4)⊆U:=by
    have hK:=KoebeQuarter.quarter D.φd D.φb.injOn
    rw[D.φ0] at hK
    exact hK.trans D.φb.mapsTo.image_subset
  have hLin:MapsTo (fun v:ℂ=>a+((q/4:ℝ):ℂ)*v) (ball 0 1) U:=by
    intro v hv
    apply hBq
    rw[mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_real,Real.norm_of_nonneg q4.le]
    exact mul_lt_of_lt_one_right q4 (mem_ball_zero_iff.1 hv)
  have hFd:DifferentiableOn ℂ F (ball 0 1):=D.ψd.comp (by fun_prop) hLin
  have hFi:InjOn F (ball 0 1):=by
    intro u hu v hv he
    have H:=add_left_cancel (D.ψb.injOn (hLin hu) (hLin hv) he)
    exact mul_left_cancel₀ (ofReal_ne_zero.2 q4.ne') H
  have hF0:F 0=0:=by simp[F,D.ψ0]
  have hFDer:‖deriv F 0‖=1/4:=by
    have hD:HasDerivAt D.ψ (deriv D.ψ a) (a+((q/4:ℝ):ℂ)*0):=by
      simpa using (D.ψd.differentiableAt (hU.mem_nhds ha)).hasDerivAt
    have H:=hD.comp (0:ℂ) (((hasDerivAt_id (0:ℂ)).const_mul ((q/4:ℝ):ℂ)).const_add a)
    have hF':deriv F 0=deriv D.ψ a*((q/4:ℝ):ℂ):=by
      change deriv (D.ψ∘fun v:ℂ=>a+((q/4:ℝ):ℂ)*v) 0=_
      simpa only [mul_one,id_eq] using H.deriv
    rw[hF',norm_mul,norm_real,
      Real.norm_of_nonneg q4.le,disk_inverse_deriv_norm hU ha D]
    change 1/q*(q/4)=1/4
    field_simp
  -- The preimage of the small physical hole is inside the tighter disk.
  have out:∀w,‖w‖<1→δ/θ^3<‖w‖→ρ/r<‖D.φ w-a‖:=by
    intro w hw h
    by_contra! hb
    let v:ℂ:=(D.φ w-a)/((q/4:ℝ):ℂ)
    have hvN:‖v‖=4*‖D.φ w-a‖/q:=by
      dsimp[v];rw[norm_div,norm_real,Real.norm_of_nonneg q4.le];ring
    have hr1:1≤r:=hr.le
    have hvB:‖v‖≤4*δ/r:=by
      rw[hvN]
      rw[eρ] at hb
      apply (div_le_div_iff₀ q0 (zero_lt_one.trans hr)).2
      have H:= (le_div_iff₀ (zero_lt_one.trans hr)).1 hb
      nlinarith
    have hvS:‖v‖≤4*s:=hvB.trans ((div_le_self (by positivity) hr1).trans (by linarith))
    have hv:‖v‖<1:=by linarith
    have hEq:F v=w:=by
      have H:a+((q/4:ℝ):ℂ)*v=D.φ w:=by
        dsimp[v];rw[mul_div_cancel₀ _ (ofReal_ne_zero.2 q4.ne'),add_sub_cancel]
      dsimp[F];rw[H,D.right _ (mem_ball_zero_iff.2 hw)]
    have HG:=UnboundedKoebeGrowth.growth hFd hFi hv
    rw[hEq,hF0,sub_zero,hFDer] at HG
    have H:=HG.trans (show 1/4*‖v‖/(1-‖v‖)^2≤1/4*‖v‖*θ by
      rw[div_eq_mul_one_div];exact mul_le_mul_of_nonneg_left (hSqBound _ (norm_nonneg _) hvS) (by positivity))
    have H4:=mul_le_mul_of_nonneg_left hvB (by norm_num:(0:ℝ)≤1/4)
    rw[show 1/4*(4*δ/r)=δ/r by ring] at H4
    have H':‖w‖≤δ/r*θ:=H.trans (mul_le_mul_of_nonneg_right H4 θ0.le)
    rw[←hθ] at H'
    have e:δ/θ^4*θ=δ/θ^3:=by field_simp
    rw[e] at H';linarith
  -- One uniformly bounded straight logarithmic segment.
  set α:=Real.log (δ/θ^3) with hα
  have hG:DifferentiableOn ℂ (fun u=>D.φ (exp u)) (re ⁻¹' Ioo α 0):=
    D.φd.comp (by fun_prop) (fun u hu=>mem_ball_zero_iff.2 (by rw[norm_exp,Real.exp_lt_one_iff];exact hu.2))
  have hm:MapsTo (fun u=>D.φ (exp u)) (re ⁻¹' Ioo α 0) O:=by
    intro u hu
    have hu1:‖exp u‖<1:=by rw[norm_exp,Real.exp_lt_one_iff];exact hu.2
    refine hO _ hu1 (out _ hu1 ?_)
    rw[norm_exp,←Real.log_lt_iff_lt_exp (by positivity)];exact hu.1
  have hW:Convex ℝ (re ⁻¹' Icc (α+ε) (-ε)):=(convex_Icc _ _).linear_preimage reLm
  have hWball:∀w∈re ⁻¹' Icc (α+ε) (-ε),ball w ε⊆re ⁻¹' Ioo α 0:=by
    intro w hw u hu
    rw[mem_ball,dist_eq_norm] at hu
    have H:|(u-w).re|<ε:=(abs_re_le_norm (u-w)).trans_lt hu
    rw[sub_re,abs_lt] at H
    exact ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have αe:α=Real.log δ-3*Real.log θ:=by rw[hα,Real.log_div δ0.ne' (by positivity),Real.log_pow];norm_num
  have lg:∀w,‖w‖≤R₁→ρ≤‖D.φ w-a‖→Complex.log w∈re ⁻¹' Icc (α+ε) (-ε)∧exp (Complex.log w)=w:=by
    intro w nw fw
    have b1:=big w (nw.trans_lt hR) fw
    have w0:0<‖w‖:=(by positivity:0<δ/θ).trans_le b1
    refine ⟨⟨?_,?_⟩,exp_log (norm_pos_iff.1 w0)⟩
    · have H:=Real.log_le_log (by positivity:0<δ/θ) b1
      rw[Real.log_div δ0.ne' θ0.ne'] at H
      rw[log_re,αe];linarith
    · have H:=Real.log_le_log w0 nw
      rw[log_re];linarith
  obtain ⟨a0,b0⟩:=lg w₀ n0 f0
  obtain ⟨a1,b1⟩:=lg w₁ n1 f1
  have key:=jn_seg hG hm hε hW hWball a0 k _ a1 (by
    refine le_trans ?_ hk
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have c1:|(Complex.log w₁-Complex.log w₀).re|≤3*Real.log θ-Real.log δ₀:=by
      have Hd:=Real.log_le_log d0 δ1
      have H₀:=a0.1
      have H₁:=a0.2
      have H₂:=a1.1
      have H₃:=a1.2
      rw[sub_re,abs_le];constructor<;>linarith
    have c2:|(Complex.log w₁-Complex.log w₀).im|≤2*π:=by
      rw[sub_im,log_im,log_im,abs_le]
      constructor<;>linarith [neg_pi_lt_arg w₀,arg_le_pi w₀,neg_pi_lt_arg w₁,arg_le_pi w₁]
    linarith)
  beta_reduce at key
  rwa[b0,b1] at key

end GeneralMultibrot.ActualB10RoundHolePath
