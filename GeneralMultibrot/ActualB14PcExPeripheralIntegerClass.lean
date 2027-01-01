/- Exact signed integer class of any single physical inner or
outer peripheral loop, via a continuous true logarithm and a
convex homotopy in the relevant closed half-plane. -/
module
public import GeneralMultibrot.ActualB14PcExLandedSuffixPeripheral
public import GeneralMultibrot.ActualAKLSLogCollarCalibration
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.AnnularCollarCover GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualAKLSLogCollarCalibration
namespace GeneralMultibrot.ActualB14PieceQc
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 3200000

def circleLoop (k:ℤ)(t:ℝ):ℂ:=exp ((t:ℂ)*(k:ℂ)*angularDeck)
def roundPeripheral (outer:Bool):Set ℂ:=
  if outer then {z|1≤‖z‖} else {z|z≠0∧‖z‖≤1}
def logPeripheral (outer:Bool):Set ℂ:=
  if outer then {z:ℂ|0≤z.re} else {z:ℂ|z.re≤0}

private theorem deck_line_re (k:ℤ)(t:ℝ):((t:ℂ)*(k:ℂ)*angularDeck).re=0:=by
  unfold angularDeck
  simp[Complex.mul_re,Complex.mul_im]
  <;> ring

private theorem logPeripheral_convex (e:Bool):Convex ℝ (logPeripheral e):=by
  cases e
  · exact convex_halfSpace_re_le 0
  · exact convex_halfSpace_re_ge 0

private theorem exp_maps_logPeripheral(e:Bool):MapsTo exp (logPeripheral e) (roundPeripheral e):=by
  cases e
  · intro z hz
    change z.re≤0 at hz
    exact ⟨exp_ne_zero _,by rw[norm_exp];exact Real.exp_le_one_iff.2 hz⟩
  · intro z hz
    change 0≤z.re at hz
    change 1≤‖exp z‖
    rw[norm_exp];exact Real.one_le_exp_iff.2 hz

theorem actual_PcEx_circle_loop (e:Bool)(k:ℤ):
    FullPath (roundPeripheral e) 1 1 (circleLoop k):=by
  refine ⟨(continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)).continuousOn,?_,?_,?_⟩
  · intro t ht
    apply exp_maps_logPeripheral e
    cases e
    · exact (deck_line_re k t).le
    · exact (deck_line_re k t).ge
  · simp[circleLoop]
  · simpa[circleLoop] using exp_int_deck k

/-- Each real loop in this single punctured disk or exterior is
homotopic to one signed integer circle, preserving the base. -/
theorem actual_PcEx_single_peripheral_integer {e:Bool}{f:ℝ→ℂ}
    (F:FullPath (roundPeripheral e) 1 1 f):
    ∃k:ℤ,Lnd (roundPeripheral e) f (circleLoop k):=by
  have hN:∀t∈I₁,f t≠0:=by
    intro t ht
    have h:=F.2.1 ht
    cases e
    · exact h.1
    · exact norm_pos_iff.1 (zero_lt_one.trans_le h)
  obtain ⟨L,hLc,hLe⟩:=exists_log_path F.1 hN
  simp only[sub_zero] at hLe
  have hE0:exp (L 0)=1:=(hLe 0 zI).trans F.2.2.1
  let M:ℝ→ℂ:=fun t=>L t-L 0
  have hMc:ContinuousOn M I₁:=hLc.sub continuousOn_const
  have hMe(t:ℝ)(ht:t∈I₁):exp (M t)=f t:=by
    dsimp[M];rw[exp_sub,hLe _ ht,hE0,div_one]
  have hM0:M 0=0:=by simp[M]
  have hM1:exp (M 1)=1:=(hMe 1 oI).trans F.2.2.2
  obtain ⟨k,hk⟩:=exp_eq_one_iff.1 hM1
  have hMk:M 1=(k:ℂ)*angularDeck:=by rw[hk];unfold angularDeck;ring
  let N:ℝ→ℂ:=fun t=>(t:ℂ)*(k:ℂ)*angularDeck
  have hN0:N 0=0:=by simp[N]
  have hN1:N 1=(k:ℂ)*angularDeck:=by simp[N]
  have hMm:MapsTo M I₁ (logPeripheral e):=by
    intro t ht
    have he:=F.2.1 ht
    have hf:‖f t‖=Real.exp (M t).re:=by rw[←hMe t ht,norm_exp]
    cases e
    · change (M t).re≤0
      exact Real.exp_le_one_iff.1 (hf ▸ he.2)
    · change 0≤(M t).re
      exact Real.one_le_exp_iff.1 (hf ▸ he)
  have hNm:MapsTo N I₁ (logPeripheral e):=by
    intro t ht
    cases e
    · exact (deck_line_re k t).le
    · exact (deck_line_re k t).ge
  have HM:FullPath (logPeripheral e) 0 ((k:ℂ)*angularDeck) M:=⟨hMc,hMm,hM0,hMk⟩
  have HN:FullPath (logPeripheral e) 0 ((k:ℂ)*angularDeck) N:=
    ⟨((Complex.continuous_ofReal.mul continuous_const).mul continuous_const).continuousOn,hNm,hN0,hN1⟩
  refine ⟨k,(actual_convex_projection_class (logPeripheral_convex e) continuous_exp.continuousOn
    (exp_maps_logPeripheral e) HM HN).congr ?_ (fun _ _=>rfl)⟩
  exact fun t ht=>hMe t ht

/-- Transport the integer statement through the real global
physical coordinate, not any homology proxy. -/
theorem actual_PcEx_physical_peripheral_integer (A:ℂ≃ₜℂ)(e:Bool)
    {f:ℝ→ℂ}(F:FullPath (A⁻¹'roundPeripheral e) (A.symm 1) (A.symm 1) f):
    ∃k:ℤ,Lnd (A⁻¹'roundPeripheral e) f (A.symm∘circleLoop k):=by
  have hf:FullPath (roundPeripheral e) 1 1 (A∘f):=by
    refine ⟨A.continuous.continuousOn.comp F.1 (mapsTo_univ _ _),fun t ht=>F.2.1 ht,?_,?_⟩
    · rw[Function.comp_apply,F.2.2.1,A.apply_symm_apply]
    · rw[Function.comp_apply,F.2.2.2,A.apply_symm_apply]
  obtain ⟨k,h⟩:=actual_PcEx_single_peripheral_integer hf
  refine ⟨k,(h.comp A.symm.continuous (fun z hz=>by change A (A.symm z)∈roundPeripheral e;simpa using hz)).congr
    (fun t ht=>A.symm_apply_apply _) (fun _ _=>rfl)⟩

end GeneralMultibrot.ActualB14PieceQc
