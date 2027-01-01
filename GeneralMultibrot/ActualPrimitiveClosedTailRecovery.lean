/-
Compact counterpart of actual annular tail straightening. Since
the initial path already lands at a genuine disk boundary, the
same interpolation is continuous even at the closed endpoint.
This is needed for PHom ⇒ compact proper homotopy, not a general
assertion that arbitrary non-locally-connected tails land.
-/
module
public import GeneralMultibrot.ActualPrimitiveRadialTailRecovery
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
namespace GeneralMultibrot.ActualPrimitiveClosedTailRecovery
set_option maxHeartbeats 2200000
variable (l:J)
def atTime(s t:I₀):I₀:=
  ⟨(1-(s:ℝ))*min (t:ℝ) (l:ℝ)+(s:ℝ)*(l:ℝ),by
    have hmin:0≤min (t:ℝ) (l:ℝ):=le_min t.property.1 l.property.1.le
    have hs:=s.property
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) hmin) (mul_nonneg hs.1 l.property.1.le)
    · have h:=mul_le_mul_of_nonneg_left (min_le_right (t:ℝ) (l:ℝ)) (sub_nonneg.2 hs.2)
      nlinarith only [h,l.property.2]⟩
def capTime(t:I₀):I₀:=atTime l 0 t
def cutTime:I₀:=⟨l,l.property.1.le,l.property.2.le⟩
lemma atTime_cont:Continuous (fun z:I₀×I₀=>atTime l z.1 z.2):=by
  apply Continuous.subtype_mk
  fun_prop
lemma capTime_cont:Continuous (capTime l):=
  (atTime_cont l).comp (continuous_const.prodMk continuous_id : Continuous (fun t:I₀=>((0:I₀),t)))
lemma atTime_le(s t:I₀):(atTime l s t:ℝ)≤l:=by
  change (1-(s:ℝ))*min (t:ℝ) (l:ℝ)+(s:ℝ)*(l:ℝ)≤(l:ℝ)
  nlinarith only [mul_le_mul_of_nonneg_left (min_le_right (t:ℝ) (l:ℝ)) (sub_nonneg.2 s.property.2)]
lemma capTime_eq {t:I₀}(ht:(t:ℝ)≤l):capTime l t=t:=by
  apply Subtype.ext
  simp [capTime,atTime,min_eq_left ht]
lemma atTime_one(t:I₀):atTime l 1 t=cutTime l:=by
  apply Subtype.ext
  simp [atTime,cutTime]
lemma atTime_cut(s:I₀):atTime l s (cutTime l)=cutTime l:=by
  apply Subtype.ext
  change (1-(s:ℝ))*min (l:ℝ) (l:ℝ)+(s:ℝ)*(l:ℝ)=(l:ℝ)
  rw [min_self]
  ring

variable (q:I₀→ℂ) (ρ:ℝ)
def closedRadius(s t:I₀):ℝ:=
  (1-(s:ℝ))*‖q (capTime l t)‖+
    (s:ℝ)*(1+(ρ-1)*((capTime l t:ℝ)/(l:ℝ)))
def closedTail(s t:I₀):ℂ:=(closedRadius l q ρ s t:ℂ)*phasePart (q (atTime l s t))

lemma closedTail_cont (hq:Continuous q)(hn:∀t:I₀,(t:ℝ)≤l→q t≠0):
    Continuous (fun z:I₀×I₀=>closedTail l q ρ z.1 z.2):=by
  have hTime:Continuous (fun z:I₀×I₀=>capTime l z.2):=(capTime_cont l).comp continuous_snd
  have hc:=hq.comp hTime
  have hReal:=continuous_subtype_val.comp hTime
  have hφ:=hq.comp (atTime_cont l)
  have hNorm:Continuous (fun z:I₀×I₀=>(‖q (atTime l z.1 z.2)‖:ℂ)):=Complex.continuous_ofReal.comp hφ.norm
  have hInv:=hNorm.inv₀ (fun z=>by exact_mod_cast norm_ne_zero_iff.2 (hn _ (atTime_le l _ _)))
  have hs:Continuous (fun z:I₀×I₀=>(z.1:ℝ)):=continuous_subtype_val.comp continuous_fst
  have hR:Continuous (fun z:I₀×I₀=>closedRadius l q ρ z.1 z.2):=by
    unfold closedRadius
    exact ((continuous_const.sub hs).mul hc.norm).add
      (hs.mul (continuous_const.add (continuous_const.mul (hReal.div_const _))))
  exact (Complex.continuous_ofReal.comp hR).mul (hInv.mul hφ)

lemma closedTail_zero {t:I₀}(ht:(t:ℝ)≤l)(hq:q t≠0):closedTail l q ρ 0 t=q t:=by
  have hn:(‖q t‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.2 hq
  have he:atTime l 0 t=t:=capTime_eq l ht
  simp [closedTail,closedRadius,phasePart,capTime_eq l ht,he,hn]
lemma closedTail_cut (s:I₀)(hρ:‖q (cutTime l)‖=ρ)(hr:0<ρ):
    closedTail l q ρ s (cutTime l)=q (cutTime l):=by
  have hn:(ρ:ℂ)≠0:=by exact_mod_cast hr.ne'
  have hR:closedRadius l q ρ s (cutTime l)=ρ:=by
    unfold closedRadius
    rw [capTime_eq l (show (cutTime l:ℝ)≤l from le_rfl),hρ,
      show (cutTime l:ℝ)=(l:ℝ) from rfl,div_self l.property.1.ne']
    ring
  simp [closedTail,hR,phasePart,atTime_cut l,hρ,hn]
lemma closedTail_one {t:I₀}(ht:(t:ℝ)≤l):
    closedTail l q ρ 1 t=((1+(ρ-1)*((t:ℝ)/(l:ℝ)):ℝ):ℂ)*phasePart (q (cutTime l)):=by
  simp [closedTail,closedRadius,atTime_one,capTime_eq l ht]

lemma closedTail_norm {s t:I₀}(hn:q (atTime l s t)≠0)(hp:0≤closedRadius l q ρ s t):
    ‖closedTail l q ρ s t‖=closedRadius l q ρ s t:=by
  simp [closedTail,Complex.norm_real,abs_of_nonneg hp,norm_phasePart hn]

lemma closedTail_bounds {R:ℝ}(hρ:1<ρ)(hρR:ρ≤R) {s t:I₀}(ht:(t:ℝ)≤l)
    (hQ:1≤‖q t‖)(hR:‖q t‖≤R)(hn:∀u:I₀,(u:ℝ)≤l→q u≠0):
    1≤‖closedTail l q ρ s t‖∧‖closedTail l q ρ s t‖≤R:=by
  have hFrac:0≤(t:ℝ)/(l:ℝ)∧(t:ℝ)/(l:ℝ)≤1:=
    ⟨div_nonneg t.property.1 l.property.1.le,(div_le_one l.property.1).2 ht⟩
  have hLin:1≤1+(ρ-1)*((t:ℝ)/(l:ℝ)):=le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hρ.le) hFrac.1)
  have hLin2:1+(ρ-1)*((t:ℝ)/(l:ℝ))≤ρ:=by
    nlinarith only [mul_le_mul_of_nonneg_left hFrac.2 (sub_nonneg.2 hρ.le)]
  have he:closedRadius l q ρ s t=(1-(s:ℝ))*‖q t‖+(s:ℝ)*(1+(ρ-1)*((t:ℝ)/(l:ℝ))):=by
    simp [closedRadius,capTime_eq l ht]
  have hPos:1≤closedRadius l q ρ s t:=by
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left hQ (sub_nonneg.2 s.property.2),
      mul_le_mul_of_nonneg_left hLin s.property.1]
  rw [closedTail_norm l q ρ (hn _ (atTime_le l _ _)) (by linarith)]
  refine ⟨hPos,?_⟩
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left hR (sub_nonneg.2 s.property.2),
    mul_le_mul_of_nonneg_left (hLin2.trans hρR) s.property.1]
lemma closedTail_strict (hρ:1<ρ) {s t:I₀}(ht:(t:ℝ)≤l)(ht0:0<(t:ℝ))
    (hQ:1<‖q t‖)(hn:∀u:I₀,(u:ℝ)≤l→q u≠0):
    1<‖closedTail l q ρ s t‖:=by
  have hLin:1<1+(ρ-1)*((t:ℝ)/(l:ℝ)):=lt_add_of_pos_right _
    (mul_pos (sub_pos.2 hρ) (div_pos ht0 l.property.1))
  have he:closedRadius l q ρ s t=(1-(s:ℝ))*‖q t‖+(s:ℝ)*(1+(ρ-1)*((t:ℝ)/(l:ℝ))):=by
    simp [closedRadius,capTime_eq l ht]
  have hP:1<closedRadius l q ρ s t:=by
    rw [he]
    by_cases hs:(s:ℝ)=1
    · simpa [hs] using hLin
    · nlinarith only [mul_lt_mul_of_pos_left hQ (sub_pos.2 (lt_of_le_of_ne s.property.2 hs)),
        mul_le_mul_of_nonneg_left hLin.le s.property.1]
  rw [closedTail_norm l q ρ (hn _ (atTime_le l _ _)) (by linarith)]
  exact hP

lemma closedTail_endpoint(s:I₀)(h0:‖q 0‖=1)(hn:∀u:I₀,(u:ℝ)≤l→q u≠0):
    ‖closedTail l q ρ s 0‖=1:=by
  have hEq:closedRadius l q ρ s 0=1:=by
    unfold closedRadius
    rw [capTime_eq l (show ((0:I₀):ℝ)≤l from l.property.1.le),h0]
    simp
  rw [closedTail_norm l q ρ (hn _ (atTime_le l _ _)) (hEq.symm ▸ zero_le_one),hEq]
end GeneralMultibrot.ActualPrimitiveClosedTailRecovery
#print axioms GeneralMultibrot.ActualPrimitiveClosedTailRecovery.closedTail_endpoint
#print axioms GeneralMultibrot.ActualPrimitiveClosedTailRecovery.closedTail_strict
