/-
Private general-degree Multibrot. Exact far-ideal end real coordinate,
continuity and strict order reversal. Source Kaarel Kurik, mandelbrot-mlc,
pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/CanonA.lean,
Apache-2.0; explicit strengthened Cf.lim_low.
-/
module
public import GeneralMultibrot.CanonicalBoundaryQU
public import GeneralMultibrot.CanonicalIntrinsicWidth

@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalStripAutomorphism

lemma Cf.lim_low_explicit {P P' : ℂ → ℂ} {h h' : ℝ} {T T' : ℂ → ℂ} {a b c d : ℝ} (C : Cf h h' T a b c d) (L : Lift P P' h h' T T') (u : ℝ) :
    let r := (h/π)*Real.log (-((d*Real.exp (π*u/h')-b)/(-c*Real.exp (π*u/h')+a)))
    r ∈ Jv h h' T ∧ Tendsto T' (𝓝[S h'] (u:ℂ)) (𝓝 ((r:ℂ)+h*I)) := by
  dsimp
  have M := C.toMob.inv L
  set E := Real.exp (π * u / h') with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hdet := C.det
  -- the image point `-r`
  have hα := C.α_pos
  have hβ := C.β_lt
  have hγ := C.γ_pos
  have hcd : 0 < c * d * E ^ 2 + -(a * d + b * c) * E + a * b := by
    have had : a * d < 0 := by linarith
    have hbc : b * c < 0 := by linarith
    have h1 : 0 < a * b := by
      have := mul_pos_of_neg_of_neg hα hbc
      exact pos_of_mul_pos_left (by linarith : 0 < a * b * c ^ 2) (sq_nonneg c)
    have h2 : 0 < c * d := by
      have := mul_pos_of_neg_of_neg hα had
      exact pos_of_mul_pos_left (by linarith : 0 < c * d * a ^ 2) (sq_nonneg a)
    have h3 : 0 < -(a * d + b * c) * E := mul_pos (by linarith) hE0
    positivity
  have h1 : (d * E + -b) * (-c * E + a) < 0 := by nlinarith
  have h2 := left_ne_zero_of_mul h1.ne
  have h3 := right_ne_zero_of_mul h1.ne
  have h4 := M.lim C.hh L.m' (exp_low u) h3 h2
  set m := (d * E + -b) / (-c * E + a) with hm0
  have hm1 : m < 0 := by
    rcases mul_neg_iff.1 h1 with h | h
    · exact div_neg_of_pos_of_neg h.1 h.2
    · exact div_neg_of_neg_of_pos h.1 h.2
  have hp := Real.pi_pos
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨?_, ?_⟩
  · change h / π * Real.log (-m) ∈ Jv h h' T
    rw [C.mem_Jv L.m]
    have e1 : π * (h / π * Real.log (-m)) / h = Real.log (-m) := by have := C.hh; field_simp
    rw [e1, Real.exp_neg, Real.exp_log (by linarith)]
    have hq : m * (-c * E + a) = d * E + -b := by rw [hm0, div_mul_cancel₀ _ h3]
    have e2 : (a * m + b) * (-c * E + a) = E := by linear_combination a * hq + E * hdet
    have e3 : (c * m + d) * (-c * E + a) = 1 := by linear_combination c * hq + hdet
    have e4 : 0 < (a * m + b) * (c * m + d) := by
      have h6 : (a * m + b) * (c * m + d) * (-c * E + a) ^ 2 = E := by linear_combination (c * m + d) * (-c * E + a) * e2 + E * e3
      exact pos_of_mul_pos_left (by rw [h6]; exact hE0) (sq_nonneg _)
    have e5 : (a * m + b) * (c * m + d) = (-m) * (a * c * -m - (a * d + b * c) + b * d * (-m)⁻¹) := by
      have := hm1.ne; field_simp; ring
    rw [e5] at e4
    exact pos_of_mul_pos_right e4 (by linarith)
  · change Tendsto T' (𝓝[S h'] (u:ℂ)) (𝓝 ((↑(h/π*Real.log (-m)):ℂ)+h*I))
    convert h4 using 2
    have e6 : log (m : ℂ) = Real.log (-m) + π * I := by
      have h5 : (m : ℂ) = exp (Real.log (-m) + π * I) := by
        rw [Complex.exp_add, exp_pi_mul_I, ← ofReal_exp, Real.exp_log (by linarith)]; push_cast; ring
      rw [h5, log_exp (by simp; linarith) (by simp)]
    rw [e6]; push_cast; field_simp


/-- Continuous strictly antitone coordinate of the far ideal interval in
the source strip, obtained from an actual boundary lift. -/
theorem actual_far_boundary {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ} {P : ι→ℂ→ℂ}
    {h : ι→ℝ} (H : Sys Y N P h) (arc : Arc P h) :
    ∃ r : ℝ→ℝ, Continuous r ∧ StrictAnti r ∧ MapsTo r univ arc.J ∧
      ∀ u : ℝ,Tendsto arc.T' (𝓝[S (h arc.f)] (u:ℂ))
        (𝓝[S (h arc.e)] ((r u:ℂ)+h arc.e*I)) := by
  obtain ⟨a,b,c,d,C⟩ := H.cf arc.L arc.N
  have hα := C.α_pos
  have hac : a*c<0 := by linarith
  have hh := C.hh
  have hh' := C.hh'
  let M : ℝ→ℝ := fun x=>(d*x-b)/(-c*x+a)
  have hden : ∀ x>0,-c*x+a≠0 := by
    intro x hx
    rcases mul_neg_iff.mp hac with ⟨ha,hc⟩|⟨ha,hc⟩
    · have : 0< -c*x+a := add_pos (mul_pos (neg_pos.mpr hc) hx) ha
      exact this.ne'
    · have : -c*x+a<0 := by nlinarith [mul_pos hc hx]
      exact this.ne
  have hdenprod : ∀ x>0,∀ y>0,0<(-c*x+a)*(-c*y+a) := by
    intro x hx y hy
    rcases mul_neg_iff.mp hac with ⟨ha,hc⟩|⟨ha,hc⟩
    · exact mul_pos (add_pos (mul_pos (neg_pos.mpr hc) hx) ha) (add_pos (mul_pos (neg_pos.mpr hc) hy) ha)
    · apply mul_pos_of_neg_of_neg <;> nlinarith [mul_pos hc hx,mul_pos hc hy]
  have hmneg : ∀ x>0,M x<0 := by
    intro x hx
    have hβ := C.β_lt
    have hγ := C.γ_pos
    have hdet := C.det
    have had : a*d<0 := by linarith
    have hbc : b*c<0 := by linarith
    have h1 : 0<a*b := by
      have := mul_pos_of_neg_of_neg hac hbc
      exact pos_of_mul_pos_left (by linarith : 0<a*b*c^2) (sq_nonneg c)
    have h2 : 0<c*d := by
      have := mul_pos_of_neg_of_neg hac had
      exact pos_of_mul_pos_left (by linarith : 0<c*d*a^2) (sq_nonneg a)
    have h3 : 0< -(a*d+b*c)*x := mul_pos (by linarith) hx
    have H : (d*x-b)*(-c*x+a)<0 := by nlinarith [mul_pos h2 (sq_pos_of_pos hx)]
    rcases mul_neg_iff.mp H with h|h
    · exact div_neg_of_pos_of_neg h.1 h.2
    · exact div_neg_of_neg_of_pos h.1 h.2
  have hmmono : StrictMonoOn M (Ioi 0) := by
    intro x hx y hy hxy
    have hd := C.det
    have e : M y-M x=(y-x)/((-c*x+a)*(-c*y+a)) := by
      have hdx : a-c*x≠0 := by convert hden x hx using 1 <;> ring
      have hdy : a-c*y≠0 := by convert hden y hy using 1 <;> ring
      have e1 : -c*x+a=a-c*x := by ring
      have e2 : -c*y+a=a-c*y := by ring
      dsimp only [M]
      rw [e1,e2]
      let D := (a-c*x)*(a-c*y)
      have hd0 : D≠0 := mul_ne_zero hdx hdy
      have ey : ((d*y-b)/(a-c*y))*D=(d*y-b)*(a-c*x) := by
        dsimp [D]
        rw [show ((d*y-b)/(a-c*y))*((a-c*x)*(a-c*y))=((d*y-b)/(a-c*y))*(a-c*y)*(a-c*x) by ring,div_mul_cancel₀ _ hdy]
      have ex : ((d*x-b)/(a-c*x))*D=(d*x-b)*(a-c*y) := by
        dsimp [D]
        rw [← mul_assoc,div_mul_cancel₀ _ hdx]
      apply mul_right_cancel₀ hd0
      change ((d*y-b)/(a-c*y)-(d*x-b)/(a-c*x))*D=((y-x)/D)*D
      rw [sub_mul,ey,ex,div_mul_cancel₀ _ hd0]
      linear_combination (y-x)*hd
    have hpos := div_pos (sub_pos.mpr hxy) (hdenprod x hx y hy)
    rw [← e] at hpos
    exact sub_pos.mp hpos
  let E : ℝ→ℝ := fun u=>Real.exp (π*u/h arc.f)
  let r : ℝ→ℝ := fun u=>(h arc.e/π)*Real.log (-M (E u))
  have hE : ∀ u,0<E u := fun _=>Real.exp_pos _
  have hmE : StrictMono E := fun x y hxy=>Real.exp_lt_exp.mpr
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy Real.pi_pos) hh')
  have hrC : Continuous r := by
    have hEc : Continuous E := by dsimp [E]; fun_prop
    have hc : Continuous (fun u=>M (E u)) := by
      dsimp [M]
      exact ((continuous_const.mul hEc).sub continuous_const).div
        ((continuous_const.mul hEc).add continuous_const) (fun u=>hden _ (hE u))
    exact ((hc.neg.log (fun u=>(neg_pos.mpr (hmneg _ (hE u))).ne')).const_mul _)
  have hrA : StrictAnti r := fun x y hxy=>by
    have hm := hmmono (hE x) (hE y) (hmE hxy)
    have hL := Real.log_lt_log (neg_pos.mpr (hmneg _ (hE y))) (neg_lt_neg hm)
    exact mul_lt_mul_of_pos_left hL (div_pos hh Real.pi_pos)
  have core : ∀ u,r u∈arc.J ∧ Tendsto arc.T' (𝓝[S (h arc.f)] (u:ℂ))
      (𝓝 ((r u:ℂ)+h arc.e*I)) := fun u=>C.lim_low_explicit arc.L u
  refine ⟨r,hrC,hrA,fun u _=>(core u).1,fun u=>?_⟩
  exact tendsto_nhdsWithin_iff.mpr ⟨(core u).2,eventually_mem_nhdsWithin.mono fun z hz=>arc.L.m' hz⟩

end GeneralMultibrot.CanonicalIdeal
