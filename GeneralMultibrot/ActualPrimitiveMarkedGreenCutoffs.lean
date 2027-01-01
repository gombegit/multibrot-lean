/- Exact numerical cutoffs for the fixed-label external comparison.
All radii are selected at the base before shrinking the parameter
neighborhood. The strict first-exit gap is c/d<ell<h, so the
comparison annulus lies under the true return cap and its d-th
power lies above the upper transition band. SOURCE ONLY. -/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace GeneralMultibrot.ActualPrimitiveMarkedGreenCutoffs
set_option autoImplicit false

theorem actual_marked_green_cutoffs {d:ℕ}(hd:2≤d)
    {c h:ℝ}(hh:0<h)(hc:0<c)(hch:c<(d:ℝ)*h):
    ∃ r a ell t u b R:ℝ,
      1<r ∧ r<a ∧ Real.exp (c/(d:ℝ))<a ∧
      a<ell ∧ ell<t ∧ t<u ∧ u<b ∧ b<R ∧
      t<ell^d ∧ u^d≤b ∧
      u<Real.exp h ∧ Real.exp c<ell^d:=by
  have hdR: (2:ℝ)≤d:=by exact_mod_cast hd
  have hd0:0<(d:ℝ):=by linarith
  let x:=Real.exp (c/(d:ℝ))
  let H:=Real.exp h
  have hx:1<x:=by
    rw[←Real.exp_zero,Real.exp_lt_exp]
    exact div_pos hc hd0
  have hxH:x<H:=by
    apply Real.exp_lt_exp.mpr
    exact (div_lt_iff₀ hd0).2 (by simpa [mul_comm] using hch)
  let ell:ℝ:=(2*x+H)/3
  have hxell:x<ell:=by dsimp [ell];linarith
  have hellH:ell<H:=by dsimp [ell];linarith
  have hell1:1<ell:=hx.trans hxell
  have hePow:ell<ell^d:=by
    have hpow:(1:ℝ)<ell^(d-1):=one_lt_pow₀ hell1 (by omega)
    have he:d=(d-1)+1:=by omega
    rw[he,pow_succ]
    nlinarith
  let t:ℝ:=(ell+min H (ell^d))/2
  have helt:ell<t:=by
    have hmin:ell<min H (ell^d):=lt_min hellH hePow
    dsimp[t];linarith
  have htH:t<H:=by
    have hmin:min H (ell^d)≤H:=min_le_left _ _
    dsimp[t];linarith
  have htPow:t<ell^d:=by
    have hmin:min H (ell^d)≤ell^d:=min_le_right _ _
    dsimp[t];linarith
  let u:ℝ:=(t+H)/2
  have htu:t<u:=by dsimp[u];linarith
  have huH:u<H:=by dsimp[u];linarith
  let a:ℝ:=(x+ell)/2
  have hxa:x<a:=by dsimp[a];linarith
  have haell:a<ell:=by dsimp[a];linarith
  let r:ℝ:=(1+a)/2
  have ha1:1<a:=hx.trans hxa
  let b:ℝ:=max u (u^d)+1
  let R:ℝ:=b+1
  have hub:u<b:=by
    have hmax:u≤max u (u^d):=le_max_left _ _
    dsimp[b];linarith
  have hup:u^d≤b:=by
    have hmax:u^d≤max u (u^d):=le_max_right _ _
    dsimp[b];linarith
  have hcp:Real.exp c<ell^d:=by
    have hx0:0<x:=by dsimp[x];positivity
    have hxPow:x^d=Real.exp c:=by
      dsimp[x]
      rw[←Real.exp_nat_mul]
      congr 1
      field_simp [hd0.ne']
    rw[←hxPow]
    exact pow_lt_pow_left₀ hxell hx0.le (by omega)
  exact ⟨r,a,ell,t,u,b,R,by dsimp[r];linarith,by dsimp[r];linarith,hxa,
    haell,helt,htu,hub,by dsimp[R];linarith,htPow,hup,huH,hcp⟩

end GeneralMultibrot.ActualPrimitiveMarkedGreenCutoffs
