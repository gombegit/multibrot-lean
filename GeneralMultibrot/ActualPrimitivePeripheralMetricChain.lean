/- Consolidated only the original unbuilt peripheral metric drafts, exact
module namespaces retained. Shared narrow imports prevent repeated kernel
startup. Original source and SHA256 preserved in private research archive. -/
module
public import GeneralMultibrot.PrimitivePeripheralWidth
public import GeneralMultibrot.CanonicalPeripheralClassCount
public import GeneralMultibrot.CanonicalPeripheralFarWidth
public import GeneralMultibrot.ActualPrimitiveTrimmedGapMetric
public import GeneralMultibrot.PhysicalHolomorphicWidth
public import GeneralMultibrot.SmoothPhysicalOverflow
@[expose] public section
noncomputable section

/- Actual source peripheral annular cover written in the TARGET
universal strip modulo e true target turns. No affine formula for the
analytic lift is assumed. The inverse strip equivalence and exact
integer deck relation supply its genuine holomorphic covering and
physical annular immersion. The period is one after explicit scaling
by the actual local degree e. -/
section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.BoundedUniversalCoverCore GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.AnnularTurnLift
namespace GeneralMultibrot.ActualPrimitivePeripheralMetricCover
set_option maxHeartbeats 3000000

/-- Literal target-strip parametrization of the genuine source
annular cover by the local peripheral integer e. -/
theorem actual_source_annular_metric_cover {X:Set ℂ}{N:Filter ℂ}{P T R:ℂ→ℂ}{h k:ℝ}{e:ℤ}
    (A:AF X N P h)(hX:IsOpen X)(hk:0<k)(he:0<e)
    (Td:DifferentiableOn ℂ T (S h))(Rd:DifferentiableOn ℂ R (S k))
    (Tm:MapsTo T (S h) (S k))(Rm:MapsTo R (S k) (S h))
    (hRT:∀z∈S h,R (T z)=z)(hTR:∀z∈S k,T (R z)=z)
    (Tp:∀z∈S h,T (z+1)=T z+e):
    AnnularStripCover (k/(e:ℝ)) X (fun z=>P (R (I*((e:ℂ)*z)))):=by
  have heR:(0:ℝ)<e:=by exact_mod_cast he
  have heC:(e:ℂ)≠0:=by exact_mod_cast he.ne'
  have hPos:0<k/(e:ℝ):=div_pos hk heR
  let f:ℂ→ℂ:=fun z=>I*((e:ℂ)*z)
  let g:ℂ→ℂ:=fun z=>(-I*z)/(e:ℂ)
  have hf:MapsTo f (verticalStrip (k/(e:ℝ))) (S k):=by
    intro z hz
    change 0<(I*((e:ℂ)*z)).im∧(I*((e:ℂ)*z)).im<k
    have hzi:z.re∈Ioo 0 (k/(e:ℝ)):=hz
    simp [Complex.mul_im,Complex.mul_re]
    exact ⟨mul_pos heR hzi.1,(by nlinarith [(lt_div_iff₀ heR).1 hzi.2])⟩
  have hg:MapsTo g (S k) (verticalStrip (k/(e:ℝ))):=by
    intro z hz
    change ((-I*z)/(e:ℂ)).re∈Ioo 0 (k/(e:ℝ))
    have heq:((e:ℤ):ℂ)=((e:ℝ):ℂ):=by push_cast;rfl
    rw [heq,Complex.div_ofReal_re]
    simp [Complex.mul_re]
    exact ⟨div_pos hz.1 heR,div_lt_div_of_pos_right hz.2 heR⟩
  have hgf(z:ℂ):g (f z)=z:=by dsimp [g,f];field_simp [heC];linear_combination (-z)*I_sq
  have hfg(z:ℂ):f (g z)=z:=by dsimp [g,f];field_simp [heC];linear_combination (-z)*I_sq
  have D:DCov (S h) P X:=⟨A.diff,A.maps,A.deriv_ne,
    fun q qd qm a ha b hb hq=>A.lift _ isOpen_ball (convex_ball _ _) q qd qm a ha b hb hq⟩
  have DR:DCov (S k) R (S h):=DCov.of_inv (isOpen_S _) Rd Td Rm Tm hTR hRT
  have DF:DCov (verticalStrip (k/(e:ℝ))) f (S k):=DCov.of_inv (strip_open _) (by unfold f;fun_prop)
    (by unfold g;fun_prop) hf hg (fun z _=>hgf z) (fun z _=>hfg z)
  have DTR:DCov (S k) (P∘R) X:=D.comp (isOpen_S _) (isOpen_S _) DR
  have C:DCov (verticalStrip (k/(e:ℝ))) ((P∘R)∘f) X:=DTR.comp (isOpen_S _) (strip_open _) DF
  refine ⟨hPos,C.maps,C.isCov (strip_open _) hX,C.diff,C.der,?_⟩
  intro z hz
  have Rp:=actual_peripheral_reverse_deck Tm Rm hRT hTR Tp
  have hfz:f z∈S k:=hf hz
  have hminus:f z+(-e:ℤ)∈S k:=CanonicalIdeal.add_mem hfz (-e)
  have hR: R (f z+(-e:ℤ))=R (f z)+(-1:ℤ):=by
    have heq:=Rp _ hminus
    push_cast at heq ⊢
    rw [neg_add_cancel_right] at heq
    linear_combination -heq
  change P (R (f (z+I)))=P (R (f z))
  have hfadd:f (z+I)=f z+(-e:ℤ):=by dsimp [f];push_cast;linear_combination (e:ℂ)*I_sq
  rw [hfadd,hR]
  exact A.per (Rm hfz) (-1)

end GeneralMultibrot.ActualPrimitivePeripheralMetricCover
end

/- The true selected annular source lift uses the target strip modulo
e physical target turns. Its periodic density has exactly e times
the actual one-turn area, even when the rest of the polynomial
covering has vastly larger degree. This is the exact degree factor
for the subsequent physical annular immersion. -/
section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped ENNReal
open GeneralMultibrot.PrimitiveActualEndMetric
namespace GeneralMultibrot.ActualPrimitivePeriodicMetricDegree
set_option maxHeartbeats 2600000

theorem actual_periodic_fundamental_measure {a:ℝ}(ha:0<a){H:Set ℝ}(hH:MeasurableSet H)
    (hPer:∀x:ℝ,∀n:ℤ,x+a*(n:ℝ)∈H↔x∈H)(e:ℕ):
    volume (Ico 0 ((e:ℝ)*a)∩H)=(e:ℝ≥0∞)*volume (Ico 0 a∩H):=by
  induction e with
  |zero=>simp
  |succ m ih=>
    let b:ℝ:=(m:ℝ)*a
    let A:=Ico 0 b∩H
    let B:=Ico b (b+a)∩H
    have hb:0≤b:=by dsimp [b];positivity
    have hba:b≤b+a:=le_add_of_nonneg_right ha.le
    have he:Ico 0 (((m+1:ℕ):ℝ)*a)∩H=A∪B:=by
      ext x
      push_cast
      rw [add_mul,one_mul]
      change (0≤x∧x<b+a)∧x∈H↔((0≤x∧x<b)∧x∈H)∨((b≤x∧x<b+a)∧x∈H)
      constructor
      · rintro ⟨⟨h0,h1⟩,h2⟩
        by_cases hx:x<b
        · exact Or.inl ⟨⟨h0,hx⟩,h2⟩
        · exact Or.inr ⟨⟨not_lt.1 hx,h1⟩,h2⟩
      · rintro (⟨⟨h0,h1⟩,h2⟩|⟨⟨h0,h1⟩,h2⟩)
        · exact ⟨⟨h0,h1.trans_le hba⟩,h2⟩
        · exact ⟨⟨hb.trans h0,h1⟩,h2⟩
    have hDis:Disjoint A B:=disjoint_left.2 (fun x hx hx'=>not_le_of_gt hx.1.2 hx'.1.1)
    have hBm:MeasurableSet B:=measurableSet_Ico.inter hH
    have hBpre:B=(fun x:ℝ=>x-b) ⁻¹' (Ico 0 a∩H):=by
      ext x
      change ((b≤x∧x<b+a)∧x∈H)↔((0≤x-b∧x-b<a)∧x-b∈H)
      have hMem:x∈H↔x-b∈H:=by
        have hh:=hPer (x-b) (m:ℤ)
        have he:x-b+a*((m:ℤ):ℝ)=x:=by dsimp [b];push_cast;ring
        rwa [he] at hh
      rw [hMem]
      constructor <;> rintro ⟨⟨h1,h2⟩,h3⟩ <;> exact ⟨⟨by linarith,by linarith⟩,h3⟩
    have hVol:volume B=volume (Ico 0 a∩H):=by
      rw [hBpre,←Measure.map_apply (by fun_prop : Measurable (fun x:ℝ=>x-b)) (measurableSet_Ico.inter hH),
        show Measure.map (fun x:ℝ=>x-b) volume=volume by simpa [sub_eq_add_neg] using map_add_right_eq_self volume (-b)]
    rw [he,measure_union hDis hBm,hVol]
    change volume (Ico 0 ((m:ℝ)*a)∩H)+volume (Ico 0 a∩H)=(↑(m+1):ℝ≥0∞)*volume (Ico 0 a∩H)
    rw [ih,Nat.cast_succ,add_mul,one_mul]

/-- True metric area for the actual local e-fold periodic annular
cover is the exact e multiple of the target one-turn metric area.
The target density support is periodic of period a; the genuine
source circumference is e*a, not the absolute degree times a. -/
theorem actual_periodic_density_degree {a:ℝ}(ha:0<a){H:Set ℝ}(hH:MeasurableSet H)
    (hPer:∀x:ℝ,∀n:ℤ,x+a*(n:ℝ)∈H↔x∈H){e:ℕ}(he:0<e):
    (∫⁻w,(density ((e:ℝ)*a) H w)^2)=(e:ℝ≥0∞)*(∫⁻w,(density a H w)^2):=by
  rw [density_energy (mul_pos (by exact_mod_cast he) ha) hH,density_energy ha hH]
  exact actual_periodic_fundamental_measure ha hH hPer e

/-- Original one-turn periodicity also gives the exact longer deck
period, so the same finite strip path test is valid in the source
annular cover of local degree e. -/
theorem actual_periodic_degree_support {a:ℝ}{H:Set ℝ}
    (hPer:∀x:ℝ,∀n:ℤ,x+a*(n:ℝ)∈H↔x∈H)(e:ℕ):
    ∀x:ℝ,∀n:ℤ,x+((e:ℝ)*a)*(n:ℝ)∈H↔x∈H:=by
  intro x n
  have hEq:x+((e:ℝ)*a)*(n:ℝ)=x+a*((n*(e:ℤ):ℤ):ℝ):=by push_cast;ring
  rw [hEq];exact hPer _ _

end GeneralMultibrot.ActualPrimitivePeriodicMetricDegree
end

/- Explicit physical push-down of an actual conformal metric, not
merely an infimum-of-width inequality. The square-sum over genuine
local fibers has exact energy and dominates every projected
subcurve length. Required by the literal Base.end_metric witness. -/
section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.PhysicalHolomorphicWidth
open GeneralMultibrot.HolomorphicImmersionArea GeneralMultibrot.LocalPathWidthTransfer
open GeneralMultibrot.CoverPathWidthTransfer
namespace GeneralMultibrot.ActualPrimitiveExplicitMetricPush
set_option maxHeartbeats 1600000

/-- Honest measurable density on the physical image of arbitrary
locally conformal immersion, preserving the entire model energy.
Every pointwise sheet density is dominated after true local scale
transport, even for arbitrarily many overlapping sheets. -/
theorem actual_explicit_conformal_metric_push {J:Type}[TopologicalSpace J][MeasurableSpace J][BorelSpace J]
    {U:Set ℂ}[PolishSpace U](hU:IsOpen U){g:ℂ→ℂ}
    (hG:DifferentiableOn ℂ g U)
    (hp:Continuous (fun z:U=>g z))(hl:locallyInjective (fun z:U=>g z))
    (r:U→ℝ≥0∞)(hr:Measurable r):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧
      (∫⁻ z,ρ z^2)=∫⁻ z,r z^2 ∂physicalArea U∧
      (∀z:U,r z≤ρ (g z)*scale g z)∧
      ∀(γ:Curve J ℂ)(β:Curve J U),
        Subcurve γ (ParametricWidth.project hp (scaleCurve (fun z=>scale g z) β))→
        length β r≤length γ ρ:=by
  let p:U→ℂ:=fun z=>g z
  let w:U→ℝ≥0∞:=fun z=>scale g z
  have hw:Measurable w:=(scale_measurable g).comp measurable_subtype_coe
  have hw0(z:U):w z≠0:=by simpa [w,scale] using local_derivative_ne_zero hU hG hl z
  have hwt(z:U):w z≠∞:=by simp [w,scale]
  let σ:U→ℝ≥0∞:=fun z=>r z*(w z)⁻¹
  have hσ:Measurable σ:=hr.mul hw.inv
  have he(z:U):σ z*w z=r z:=by
    dsimp [σ]
    rw [mul_assoc,ENNReal.inv_mul_cancel (hw0 z) (hwt z),mul_one]
  let ρ:=squarePush p σ
  have hρ:Measurable ρ:=ENNReal.continuous_rpow_const.measurable.comp
    (local_fiber_measurable hp hl (hσ.pow_const 2))
  have hEnergy:(∫⁻z,ρ z^2)=∫⁻z,r z^2 ∂physicalArea U:=by
    calc
      (∫⁻z,ρ z^2)=∫⁻z,(σ z)^2 ∂localArea hp hl volume:=by
        simp only [ρ,squarePush_sq]
        exact local_integral_fiber hp hl volume (hσ.pow_const 2)
      _=∫⁻z,r z^2 ∂physicalArea U:=by
        rw [sheet_area_eq_jacobian hU hG hp hl]
        change (∫⁻z,(σ z)^2 ∂(physicalArea U).withDensity (fun z=>(w z)^2))=_
        rw [lintegral_withDensity_eq_lintegral_mul _ (hw.pow_const 2) (g:=fun z=>(σ z)^2) (hσ.pow_const 2)]
        apply lintegral_congr
        intro z
        change (w z)^2*(σ z)^2=r z^2
        rw [mul_comm,←mul_pow,he]
  have hPoint(z:U):r z≤ρ (g z)*w z:=by
    rw [←he z]
    exact mul_le_mul_left (local_le_squarePush σ z) _
  refine ⟨ρ,hρ,hEnergy,hPoint,?_⟩
  intro γ β hsub
  have hLen:length β r=length (scaleCurve w β) σ:=by rw [length_scale hw hσ,funext he]
  calc
    length β r=length (scaleCurve w β) σ:=hLen
    _≤length (ParametricWidth.project hp (scaleCurve w β)) ρ:=by
      unfold length ParametricWidth.project ρ
      exact lintegral_mono (fun t=>local_le_squarePush σ ((scaleCurve w β).path t))
    _≤length γ ρ:=subcurve_length_le hsub hρ

end GeneralMultibrot.ActualPrimitiveExplicitMetricPush
end

/- The true finite peripheral end test density, constructed on the
actual source annular quotient with e target turns and pushed through
the genuine holomorphic immersion to the source plane. Exact energy
factor e and one extra unit of area for the finite trim; pointwise
pullback domination retains actual physical lengths. -/
section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.PrimitiveActualEndMetric GeneralMultibrot.ActualPrimitiveTrimmedGapMetric
open GeneralMultibrot.ActualPrimitivePeriodicMetricDegree GeneralMultibrot.ActualPrimitiveExplicitMetricPush
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.RectangularTrimming GeneralMultibrot.ParametricWidth GeneralMultibrot.PhysicalHolomorphicWidth
open GeneralMultibrot.HolomorphicImmersionArea
open GeneralMultibrot.CanonicalIdeal
namespace GeneralMultibrot.ActualPrimitiveSourceEndMetric
set_option maxHeartbeats 3500000

/-- Actual local e-turn physical peripheral density. The original
one-turn metric area ≤L is the explicit selected-gap bound. The
result is a true measurable density on the source plane, with
energy≤e*(L+1), and dominates the genuine e-turn annular metric
at every point under its immersion. -/
theorem actual_source_peripheral_density {X:Set ℂ}{P:ℂ→ℂ}{k:ℝ}{e:ℕ}(hk:0<k)(he:0<e)
    (A:AnnularStripCover (k/(e:ℝ)) X P){H:Set ℝ}(hH:MeasurableSet H)
    (hPer:∀x:ℝ,∀n:ℤ,x+(1/k)*(n:ℝ)∈H↔x∈H)
    {L ε:ℝ}(hL:0≤L)(hε:0≤ε)(hε8:ε≤1/8)(hSmall:8*ε*(L+1)≤1)
    (hEnergy:(∫⁻w,(density (1/k) H w)^2)≤ENNReal.ofReal L):
    let U:=roundAnnulus (k/(e:ℝ))
    ∃Q:ℂ→ℂ,∃ρ:ℂ→ℝ≥0∞,
      DifferentiableOn ℂ Q U∧MapsTo Q U X∧
      (∀z∈verticalStrip (k/(e:ℝ)),Q (annularExp z)=P z)∧
      Measurable ρ∧(∫⁻w,ρ w^2)≤ENNReal.ofReal ((e:ℝ)*(L+1))∧
      ∀w∈U,ENNReal.ofReal ((1-2*ε)⁻¹)*density ((e:ℝ)/k) H w≤ρ (Q w)*scale Q w:=by
  intro U
  obtain ⟨Q,Qd,Qm,Qne,Qp⟩:=peripheral_descended_immersion A
  have hU:IsOpen U:=round_annulus_open (k/(e:ℝ))
  letI:PolishSpace U:=hU.polishSpace
  let q:U→ℂ:=fun z=>Q z
  have hq:Continuous q:=continuousOn_iff_continuous_domRestrict.1 Qd.continuousOn
  have hqi:=actual_holomorphic_local_inj hU Qd Qne
  have ha:0<(e:ℝ)/k:=div_pos (by exact_mod_cast he) hk
  let l:ℝ:=(1-2*ε)⁻¹
  have hl:0<l:=inv_pos.2 (by linarith)
  let r:U→ℝ≥0∞:=fun w=>ENNReal.ofReal l*density ((e:ℝ)/k) H w
  have hr:Measurable r:=measurable_const.mul ((density_meas ha hH).comp measurable_subtype_coe)
  obtain ⟨ρ,hρ,hρE,hρP,hρL⟩:=actual_explicit_conformal_metric_push (J:=ℝ) hU Qd hq hqi r hr
  have hEE:(∫⁻ w,(density ((e:ℝ)/k) H w)^2)=(e:ℝ≥0∞)*(∫⁻w,(density (1/k) H w)^2):=by
    have heq:(e:ℝ)/k=(e:ℝ)*(1/k):=by ring
    rw [heq];exact actual_periodic_density_degree (one_div_pos.2 hk) hH hPer he
  have hBound:(∫⁻w,r w^2 ∂physicalArea U)≤ENNReal.ofReal ((e:ℝ)*(L+1)):=by
    let R:ℂ→ℝ≥0∞:=fun w=>ENNReal.ofReal l*density ((e:ℝ)/k) H w
    have hRm:Measurable R:=measurable_const.mul (density_meas ha hH)
    have hSum:(∫⁻w,R w^2)= (ENNReal.ofReal l)^2*(∫⁻w,(density ((e:ℝ)/k) H w)^2):=by
      simp only [R,mul_pow]
      rw [lintegral_const_mul _ ((density_meas ha hH).pow_const 2)]
    calc
      (∫⁻w,r w^2 ∂physicalArea U)≤∫⁻w,R w^2:=by
        change (∫⁻w:U,R w^2 ∂volume.comap Subtype.val)≤_
        rw [lintegral_subtype_comap hU.measurableSet (fun w=>(R w)^2)]
        exact setLIntegral_le_lintegral _ _
      _=(ENNReal.ofReal l)^2*((e:ℝ≥0∞)*(∫⁻w,(density (1/k) H w)^2)):=by rw [hSum,hEE]
      _≤(ENNReal.ofReal l)^2*((e:ℝ≥0∞)*ENNReal.ofReal L):=by gcongr
      _=ENNReal.ofReal ((e:ℝ)*(l^2*L)):=by
        have heR:0≤(e:ℝ):=by positivity
        have hlL:0≤l^2*L:=mul_nonneg (sq_nonneg _) hL
        rw [ENNReal.ofReal_mul heR,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow hl.le]
        rw [ENNReal.ofReal_natCast]
        ac_rfl
      _≤ENNReal.ofReal ((e:ℝ)*(L+1)):=ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (tiny_trim_energy_budget hL hε hε8 hSmall) (by positivity))
  exact ⟨Q,ρ,Qd,Qm,Qp,hρ,hρE.trans_le hBound,fun w hw=>hρP ⟨w,hw⟩⟩

end GeneralMultibrot.ActualPrimitiveSourceEndMetric
end

/- A single true measurable density on the original unsmoothed source
peripheral annulus controls every finite smooth physical gap crossing.
No abstract path-speed or local degree table is used: the true local
e-turn quotient is composed with the ordinary exponential and the
physical derivative is identified by the chain rule on the interval. -/
section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.PrimitiveActualEndMetric GeneralMultibrot.ActualPrimitiveTrimmedGapMetric
open GeneralMultibrot.ActualPrimitivePeriodicMetricDegree GeneralMultibrot.ActualPrimitiveSourceEndMetric
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ParametricWidth GeneralMultibrot.PhysicalHolomorphicWidth
open GeneralMultibrot.HolomorphicImmersionArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.BoundedCoverWidth
namespace GeneralMultibrot.ActualPrimitiveSourceEndLength
set_option maxHeartbeats 3500000

/-- True physical source gap lengths, simultaneously for arbitrary
finite smooth subsegments crossing from the low end to the omitted
intervals of the far end. The metric depends on the end and trim only,
not on the leaf. -/
theorem actual_source_end_metric_lengths {X:Set ℂ}{P:ℂ→ℂ}{k:ℝ}{e:ℕ}(hk:0<k)(he:0<e)
    (A:AnnularStripCover (k/(e:ℝ)) X P){C:Set ℝ}
    (hPer:∀x:ℝ,∀n:ℤ,infDist (x+(1/k)*(n:ℝ)) C≤1↔infDist x C≤1)
    {L ε:ℝ}(hL:0≤L)(hε:0≤ε)(hε8:ε≤1/8)(hSmall:8*ε*(L+1)≤1)
    (hEnergy:(∫⁻w,(density (1/k) {x|infDist x C≤1} w)^2)≤ENNReal.ofReal L):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻w,ρ w^2)≤ENNReal.ofReal ((e:ℝ)*(L+1))∧
    ∀{s t:ℝ}{x y x' y':ℝ→ℝ}{γ v:ℝ→ℂ},s<t→
      (∀u∈Icc s t,HasDerivAt x (x' u) u)→(∀u∈Icc s t,HasDerivAt y (y' u) u)→
      ContinuousOn x' (Icc s t)→ContinuousOn y' (Icc s t)→
      (∀u∈Icc s t,y u∈Ioo 0 1)→y s≤ε→1-ε≤y t→infDist (x t) C≤ε→
      (∀u∈Icc s t,γ u=P (((y u:ℂ)+x u*I)/(((e:ℝ)/k:ℝ):ℂ)))→
      (∀u∈Icc s t,HasDerivAt γ (v u) u)→1≤∫⁻u in Ioc s t,ρ (γ u)*‖v u‖ₑ:=by
  let H:Set ℝ:={x|infDist x C≤1}
  have hH:MeasurableSet H:=(continuous_infDist_pt C).measurable measurableSet_Iic
  obtain ⟨Q,ρ,Qd,Qm,Qp,hρ,hρE,hρP⟩:=actual_source_peripheral_density hk he A hH hPer hL hε hε8 hSmall hEnergy
  refine ⟨ρ,hρ,hρE,?_⟩
  intro s t x y x' y' γ v hst hx hy hxc hyc hStrip h0 h1 h2 hEq hDer
  let a:ℝ:=(e:ℝ)/k
  have ha:0<a:=div_pos (by exact_mod_cast he) hk
  have hAeq:1/a=k/(e:ℝ):=by dsimp [a];field_simp
  have hPer':∀x:ℝ,∀n:ℤ,infDist (x+a*(n:ℝ)) C≤1↔infDist x C≤1:=by
    have hA:a=(e:ℝ)*(1/k):=by dsimp [a];ring
    rw [hA];exact actual_periodic_degree_support (H:=H) hPer e
  let z:ℝ→ℂ:=fun u=>(y u:ℂ)+x u*I
  let z':ℝ→ℂ:=fun u=>(y' u:ℂ)+x' u*I
  let w:ℝ→ℂ:=fun u=>expA a (z u)
  let w':ℝ→ℂ:=fun u=>(coeff a*w u)*z' u
  have hZS(u:ℝ)(hu:u∈Icc s t):z u/a∈verticalStrip (k/(e:ℝ)):=by
    change ((z u)/(a:ℂ)).re∈Ioo 0 (k/(e:ℝ))
    rw [Complex.div_ofReal_re,←hAeq]
    have hz:(z u).re∈Ioo 0 1:=by simpa [z] using hStrip u hu
    exact ⟨div_pos hz.1 ha,div_lt_div_of_pos_right hz.2 ha⟩
  have hW(u:ℝ)(hu:u∈Icc s t):w u∈roundAnnulus (k/(e:ℝ)):=annularExp_maps (hZS u hu)
  have hZW(u:ℝ)(hu:u∈Icc s t):HasDerivAt z (z' u) u:=by
    exact (hy u hu).ofReal_comp.add ((hx u hu).ofReal_comp.mul_const I)
  have hWD(u:ℝ)(hu:u∈Icc s t):HasDerivAt w (w' u) u:=by
    have hh:=(expA_deriv a (z u)).scomp u (hZW u hu)
    simpa only [w',w,Function.comp_def,smul_eq_mul,mul_comm] using hh
  have hγ(u:ℝ)(hu:u∈Icc s t):γ u=Q (w u):=(hEq u hu).trans (Qp _ (hZS u hu)).symm
  have hVel(u:ℝ)(hu:u∈Icc s t):‖v u‖ₑ=scale Q (w u)*‖w' u‖ₑ:=by
    have hQder:HasDerivAt Q (deriv Q (w u)) (w u):=
      (Qd.differentiableAt ((round_annulus_open _).mem_nhds (hW u hu))).hasDerivAt
    have hComp:HasDerivAt (Q∘w) (w' u*deriv Q (w u)) u:=by
      simpa [smul_eq_mul] using hQder.scomp u (hWD u hu)
    have hWithin:HasDerivWithinAt γ (w' u*deriv Q (w u)) (Icc s t) u:=
      hComp.hasDerivWithinAt.congr_of_mem hγ hu
    have hUnique:=uniqueDiffOn_Icc hst u hu
    have hVe:v u=w' u*deriv Q (w u):=((hDer u hu).hasDerivWithinAt.derivWithin hUnique).symm.trans (hWithin.derivWithin hUnique)
    rw [hVe,eNorm_mul,scale,mul_comm]
  let l:ℝ≥0∞:=ENNReal.ofReal ((1-2*ε)⁻¹)
  have hPoint(u:ℝ)(hu:u∈Ioc s t):l*(density a H (w u)*‖w' u‖ₑ)≤ρ (γ u)*‖v u‖ₑ:=by
    have huc:=Ioc_subset_Icc_self hu
    have hp:=hρP (w u) (hW u huc)
    rw [hγ u huc,hVel u huc,←mul_assoc,←mul_assoc]
    exact mul_le_mul_left hp _
  have hInt:=actual_finite_density_end_length ha hPer' hst hε (by linarith : ε<1/2) hx hy hxc hyc hStrip h0 h1 h2
  have hOne:l*ENNReal.ofReal (1-2*ε)=1:=by
    rw [←ENNReal.ofReal_mul (inv_nonneg.2 (by linarith)),inv_mul_cancel₀ (by linarith :1-2*ε≠0),ENNReal.ofReal_one]
  calc
    1=l*ENNReal.ofReal (1-2*ε):=hOne.symm
    _≤l*(∫⁻u in Ioc s t,density a H (w u)*‖w' u‖ₑ):=mul_le_mul_right hInt _
    _=(∫⁻u in Ioc s t,l*(density a H (w u)*‖w' u‖ₑ)):=(lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _≤_:=setLIntegral_mono' measurableSet_Ioc hPoint

end GeneralMultibrot.ActualPrimitiveSourceEndLength
end
