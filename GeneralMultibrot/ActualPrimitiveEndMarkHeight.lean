/- Uniform ordinary-exterior heights on the actual marked physical
frontier. The literal logarithm in UniversalEnd.log_mark, not an
assumed prime-end boundary extension, gives degree one after the
specified rotation and normalization. Apply the checked strip Harnack
bound directly. -/
module
public import GeneralMultibrot.ActualPrimitiveStripGain
public import GeneralMultibrot.CanonicalOrdinaryInnerCollar
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualPrimitiveStripGain
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualPrimitiveEndMarkHeight
set_option maxHeartbeats 3600000

def lowerExteriorLevel (t:ℝ):ℝ:=Real.exp (2*Real.pi*(Real.exp (-(2/t))*t))
def upperExteriorLevel (t:ℝ):ℝ:=Real.exp (2*Real.pi*(Real.exp (2/t)*t))

theorem actual_end_mark_height {K X:Set ℂ}{φ θ Q:ℂ→ℂ}{h:ℝ}
    (E:ExteriorPair K φ θ)(A:UniversalEnd X (𝓝ˢ K) θ Q h)(hX:X⊆Kᶜ)
    {t:ℝ}(ht:0<t)(hth:4*t≤h):
    ∀w∈S h,w.im=t→lowerExteriorLevel t≤‖θ (Q w)‖∧‖θ (Q w)‖≤upperExteriorLevel t:=by
  obtain ⟨l,ld,le,lp⟩:=A.log_mark
  let B:ℂ→ℂ:=fun z=>I*l z/((2*Real.pi:ℝ):ℂ)
  let G:ℂ→ℂ:=fun z=>-I*B (I*z)
  have hπ:0<2*Real.pi:=by positivity
  have hπC:((2*Real.pi:ℝ):ℂ)≠0:=by exact_mod_cast hπ.ne'
  have hBd:DifferentiableOn ℂ B (S h):=(ld.const_mul I).div_const _
  have hBper:∀z∈S h,B (z+1)=B z+1:=by
    intro z hz
    dsimp[B]
    rw[lp z hz]
    push_cast
    field_simp [show (Real.pi:ℂ)≠0 by exact_mod_cast Real.pi_pos.ne']
    linear_combination (-2*(Real.pi:ℝ):ℂ)*Complex.I_sq
  have hBint:=actual_peripheral_lift_int_shift (e:=1) (by simpa using hBper)
  have hMap:MapsTo (fun z:ℂ=>I*z) (verticalStrip h) (S h):=by
    intro z hz;simpa[S,verticalStrip] using hz
  have hLogIm:∀z∈S h,(B z).im=(Real.log ‖θ (Q z)‖)/(2*Real.pi):=by
    intro z hz
    have he:=congrArg norm (le z hz)
    rw[Complex.norm_exp] at he
    dsimp[B]
    rw[Complex.div_ofReal_im]
    simp[mul_im,←he,Real.log_exp]
  have hLog:∀z∈verticalStrip h,(G z).re=(Real.log ‖θ (Q (I*z))‖)/(2*Real.pi):=by
    intro z hz
    change (-I*B (I*z)).re=_
    rw[show (-I*B (I*z)).re=(B (I*z)).im by simp[mul_re],hLogIm _ (hMap hz)]
  have H:EndMap G h:=by
    refine ⟨(hBd.comp (by fun_prop) hMap).const_mul (-I),?_,?_,?_⟩
    · intro z hz n
      have he:I*(z+(n:ℂ)*I)=I*z+((-n:ℤ):ℂ):=by push_cast;linear_combination (n:ℂ)*Complex.I_sq
      dsimp[G]
      rw[he,hBint _ (hMap hz)]
      push_cast
      ring
    · intro z hz
      rw[hLog _ hz]
      exact div_pos (Real.log_pos (E.theta_maps (hX (A.af.maps (hMap hz))))) hπ
    · intro ε hε
      let O:=K∪{x:ℂ|‖θ x‖<Real.exp ((2*Real.pi)*ε)}
      have hO:O∈𝓝ˢ K:=by
        rw[mem_nhdsSet_iff_forall]
        intro x hx
        filter_upwards[E.near hx (Real.one_lt_exp_iff.2 (mul_pos hπ hε))] with z hz
        by_cases hzK:z∈K
        · exact Or.inl hzK
        · exact Or.inr (hz hzK)
      obtain ⟨δ,hδ,hLow⟩:=A.af.low O hO
      refine ⟨δ,hδ,?_⟩
      intro z hz hzδ
      have hS:=hMap hz
      have hzIm:(I*z).im<δ:=by simpa using hzδ
      have hQ:Q (I*z)∈Kᶜ:=hX (A.af.maps hS)
      have hNorm:‖θ (Q (I*z))‖<Real.exp (2*Real.pi*ε):= (hLow _ hS hzIm).resolve_left hQ
      rw[hLog _ hz,div_lt_iff₀ hπ]
      have hL:=Real.log_lt_log (one_pos.trans (E.theta_maps hQ)) hNorm
      simpa[Real.log_exp,mul_comm] using hL
  intro w hw hwt
  let z:ℂ:= -I*w
  have hz0:z.re=t:=by simp[z,mul_re,hwt]
  have hz:z∈verticalStrip h:=by change 0<z.re∧z.re<h;rw[hz0];constructor<;>linarith
  have hIw:I*z=w:=by dsimp[z];rw[←mul_assoc];simp[Complex.I_mul_I]
  obtain ⟨hLo,hHi⟩:=end_harnack H ht hth (show 0<z.re by rwa[hz0]) (by rw[hz0])
  rw[hLog _ hz,hIw,hz0] at hLo hHi
  have hN:0<‖θ (Q w)‖:=one_pos.trans (E.theta_maps (hX (A.af.maps hw)))
  rw[le_div_iff₀ hπ] at hLo
  rw[div_le_iff₀ hπ] at hHi
  constructor
  · change Real.exp (2*Real.pi*(Real.exp (-(2/t))*t))≤‖θ (Q w)‖
    rw[←Real.exp_log hN,Real.exp_le_exp]
    nlinarith
  · change ‖θ (Q w)‖≤Real.exp (2*Real.pi*(Real.exp (2/t)*t))
    rw[←Real.exp_log hN,Real.exp_le_exp]
    nlinarith

end GeneralMultibrot.ActualPrimitiveEndMarkHeight
