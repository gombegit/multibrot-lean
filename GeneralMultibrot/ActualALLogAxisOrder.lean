/- Exact increasing real boundary lift of the genuine complete
ordinary circle homeomorphism, with the deck already calibrated
at infinity. No circular or modulo-one relabeling. -/
module
public import GeneralMultibrot.ActualALClosedExteriorLogDeck

@[expose] public section
open Set Filter Topology Complex Function Metric
open scoped Real
open GeneralMultibrot.ActualALHybridCircleExtension GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualALLogAxisOrder
set_option maxHeartbeats 1800000

lemma actual_positive_deck_continuous_injective_mono {f:ℝ→ℝ}{a b:ℝ}
    (ha:0<a)(hb:0<b)(hc:Continuous f)(hi:Injective f)(hPer:∀x,f (x+a)=f x+b):StrictMono f:=by
  have hNat(x:ℝ)(n:ℕ):f (x+n*a)=f x+n*b:=by
    induction n with
    | zero=>simp
    | succ n ih=>rw[show x+((n+1:ℕ):ℝ)*a=(x+n*a)+a by push_cast;ring,hPer,ih];push_cast;ring
  intro x y hxy
  by_contra! h
  have hlt:f y<f x:=lt_of_le_of_ne h (fun he=>hxy.ne' (hi he))
  obtain ⟨n,hn⟩:=exists_nat_gt ((y-x)/a)
  have hn0:0<(n:ℝ):=(div_pos (sub_pos.mpr hxy) ha).trans hn
  have hZ:y<x+n*a:=by
    have he: y-x<(n:ℝ)*a:=(div_lt_iff₀ ha).mp hn
    linarith
  have hfZ:f x<f (x+n*a):=by rw[hNat];linarith[mul_pos hn0 hb]
  obtain ⟨z,hz,he⟩:=intermediate_value_Icc hZ.le hc.continuousOn
    (show f x∈Icc (f y) (f (x+n*a)) from ⟨hlt.le,hfZ.le⟩)
  exact (not_le_of_gt hxy) ((hi he) ▸ hz.1)

theorem actual_log_axis_order {G G':ℂ→ℂ}(C:OrdinaryCircleTransport G G')
    {L:ℂ→ℂ}(hL:Continuous L)
    (hAxis:∀y:ℝ,exp (L ((y:ℂ)*I))=C.b (exp ((y:ℂ)*I))∧(L ((y:ℂ)*I)).re=0)
    (hPer:∀z:ℂ,L (z+2*Real.pi*I)=L z+2*Real.pi*I)
    {c:ℂ}(hcR:c.re=0)(hcE:exp c=1):
    let f:ℝ→ℝ:=fun x=>(L ((x:ℂ)*I)+c).im
    Continuous f∧StrictMono f∧(∀x,f (x+2*Real.pi)=f x+2*Real.pi):=by
  intro f
  let deck:ℂ:=2*Real.pi*I
  have hNat(z:ℂ)(n:ℕ):L (z+(n:ℂ)*deck)=L z+(n:ℂ)*deck:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw[show z+(↑(n+1):ℂ)*deck=(z+(n:ℂ)*deck)+deck by push_cast;ring,hPer,ih]
      push_cast;ring
  have hInt(z:ℂ)(n:ℤ):L (z+(n:ℂ)*deck)=L z+(n:ℂ)*deck:=by
    cases n with
    | ofNat n=>exact_mod_cast hNat z n
    | negSucc n=>
      have he:=hNat (z+(Int.negSucc n:ℂ)*deck) (n+1)
      rw[show z+(Int.negSucc n:ℂ)*deck+((n+1:ℕ):ℂ)*deck=z by push_cast;ring] at he
      push_cast at he ⊢
      linear_combination -he
  have hC:Continuous f:=continuous_im.comp ((hL.comp (by fun_prop)).add continuous_const)
  have hReal(x:ℝ):(L ((x:ℂ)*I)+c).re=0:=by simp[hAxis x |>.2,hcR]
  have hFper(x:ℝ):f (x+2*Real.pi)=f x+2*Real.pi:=by
    change (L (((x+2*Real.pi:ℝ):ℂ)*I)+c).im=(L ((x:ℂ)*I)+c).im+2*Real.pi
    rw[show (((x+2*Real.pi:ℝ):ℂ)*I)=(x:ℂ)*I+2*Real.pi*I by push_cast;ring,hPer]
    simp[mul_re,mul_im];ring
  have hFi:Injective f:=by
    intro x y he
    have he':L ((x:ℂ)*I)+c=L ((y:ℂ)*I)+c:=by apply Complex.ext <;> simp[hReal x,hReal y,show (L ((x:ℂ)*I)+c).im=(L ((y:ℂ)*I)+c).im from he]
    have heL:L ((x:ℂ)*I)=L ((y:ℂ)*I):=add_right_cancel he'
    have heB:C.b (exp ((x:ℂ)*I))=C.b (exp ((y:ℂ)*I)):=by rw[←(hAxis x).1,←(hAxis y).1,heL]
    have hxS:exp ((x:ℂ)*I)∈sphere (0:ℂ) 1:=mem_sphere_zero_iff_norm.mpr (by rw[norm_exp];simp)
    have hyS:exp ((y:ℂ)*I)∈sphere (0:ℂ) 1:=mem_sphere_zero_iff_norm.mpr (by rw[norm_exp];simp)
    have heP:exp ((x:ℂ)*I)=exp ((y:ℂ)*I):=by
      rw[←C.inv.2 hxS,heB,C.inv.2 hyS]
    obtain ⟨n,hn⟩:=exp_eq_exp_iff_exists_int.mp heP.symm
    have hn':(y:ℂ)*I=(x:ℂ)*I+(n:ℂ)*deck:=by dsimp[deck];linear_combination hn
    rw[hn',hInt] at heL
    have hN:n=0:=by
      have hz:(n:ℂ)*deck=0:=by linear_combination -heL
      have hD:deck≠0:=by dsimp[deck];exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
      exact_mod_cast (mul_eq_zero.mp hz).resolve_right hD
    have heX:=congrArg Complex.im hn'
    simpa[hN] using heX.symm
  exact ⟨hC,actual_positive_deck_continuous_injective_mono (by positivity:0<2*Real.pi) (by positivity) hC hFi hFper,hFper⟩

end GeneralMultibrot.ActualALLogAxisOrder
