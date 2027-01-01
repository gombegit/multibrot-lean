/- Actual finite-cut old-hole clamping. A centered Schoenflies
clamp extends across an arbitrary full continuum minus one marked
point; its restriction to the ordinary exterior is homotopic to
the identity there, with support in the same true equipotential
Jordan disk. No boundary local connectivity is used. -/
module
public import GeneralMultibrot.ActualRoundInsideConnected
public import GeneralMultibrot.ActualJordanRadialRetraction
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function Bornology unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.ActualJordanRadialRetraction
namespace GeneralMultibrot.ActualDLOldHoleClamp
set_option maxHeartbeats 2200000

theorem actual_round_disk_jordan {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nonempty)
    (E:ExteriorPair K φ θ){R:ℝ}(hR:1<R):
    let D:=roundInside K θ R
    TauCeti.IsJordanDomain D∧K⊆D∧closure D=closedOrdinaryDisk K θ R∧frontier D=φ '' sphere 0 R:=by
  let D:=roundInside K θ R
  let C:=φ '' sphere 0 R
  have hEq:D={z|ordinaryNorm K θ z<R}:=ordinaryNorm_roundInside_eq hR
  have hN:=ordinaryNorm_continuous hK E
  have hDo:IsOpen D:=hEq.symm ▸ isOpen_lt hN continuous_const
  have hKD:K⊆D:=fun z hz=>Or.inl hz
  have hDc:IsPreconnected D:=actual_round_inside_preconnected hK hKc hKn E hR
  have hCeq:C={z|ordinaryNorm K θ z=R}:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      have hwE:w∈exterior:=by change 1<‖w‖;rw[mem_sphere_zero_iff_norm.1 hw];exact hR
      change ordinaryNorm K θ (φ w)=R
      rw[ordinaryNorm,if_neg (E.phi_maps hwE),E.left w hwE,mem_sphere_zero_iff_norm.1 hw]
    · intro hz
      have hzK:z∉K:=fun h=>by simp [ordinaryNorm,h] at hz;linarith
      refine ⟨θ z,mem_sphere_zero_iff_norm.2 ?_,E.right z hzK⟩
      simpa [ordinaryNorm,hzK] using hz
  have hFrSub:frontier D⊆C:=by
    rw[hCeq,hDo.frontier_eq,hEq]
    rintro z ⟨hz,hz'⟩
    have hcSub:closure {z|ordinaryNorm K θ z<R}⊆{z|ordinaryNorm K θ z≤R}:=
      closure_minimal (fun _ hz=>show ordinaryNorm K θ _≤R from le_of_lt hz) (isClosed_le hN continuous_const)
    have hle:ordinaryNorm K θ z≤R:=hcSub hz
    exact le_antisymm hle (not_lt.1 hz')
  have hS:MapsTo (fun t:ℝ=>((t:ℂ))) (Ioi 1) exterior:=fun t ht=>by
    change 1<‖(t:ℂ)‖;rw[norm_real,Real.norm_of_nonneg (zero_le_one.trans ht.le)];exact ht
  have hFr:C⊆frontier D:=by
    rintro z ⟨w,hw,rfl⟩
    have hwN:‖w‖=R:=mem_sphere_zero_iff_norm.1 hw
    have hwE:w∈exterior:=show 1<‖w‖ from hwN.symm ▸ hR
    have hNφ:ordinaryNorm K θ (φ w)=R:=show φ w∈{z|ordinaryNorm K θ z=R} from hCeq ▸ mem_image_of_mem φ hw
    have hNot:φ w∉D:=by rw[hEq];simpa only[mem_setOf_eq,hNφ,lt_self_iff_false,not_false_eq_true]
    let g:ℝ→ℂ:=fun t=>φ ((t/R:ℝ)*w)
    have hgR:g R=φ w:=by dsimp[g];rw[div_self (show R≠0 by linarith),ofReal_one,one_mul]
    have hgC:ContinuousAt g R:=by
      apply E.phi_diff.continuousOn.continuousAt ?_ |>.comp (by fun_prop)
      exact (isOpen_lt continuous_const continuous_norm).mem_nhds (show (R/R:ℝ)*w∈exterior from by rw[div_self (show R≠0 by linarith),ofReal_one,one_mul];exact hwE)
    have hgl:Tendsto g (𝓝[<] R) (𝓝 (φ w)):=hgR ▸ (hgC.tendsto.mono_left nhdsWithin_le_nhds)
    have hge:∀ᶠ t:ℝ in 𝓝[<] R,g t∈D:=by
      filter_upwards [Ioo_mem_nhdsLT hR] with t ht
      have htN:‖((t/R:ℝ):ℂ)*w‖=t:=by
        rw[norm_mul,norm_real,Real.norm_of_nonneg (div_nonneg (zero_le_one.trans ht.1.le) (zero_le_one.trans hR.le)),hwN]
        field_simp
      have hte:((t/R:ℝ):ℂ)*w∈exterior:=show 1<‖((t/R:ℝ):ℂ)*w‖ from htN.symm ▸ ht.1
      exact Or.inr ⟨E.phi_maps hte,by dsimp[g];rw[E.left _ hte,htN];exact ht.2⟩
    exact hDo.frontier_eq ▸ ⟨mem_closure_of_tendsto hgl hge,hNot⟩
  have hFrEq:frontier D=C:=subset_antisymm hFrSub hFr
  have hCl:closure D=closedOrdinaryDisk K θ R:=by
    ext z;constructor
    · intro hz
      exact closure_minimal (show D⊆closedOrdinaryDisk K θ R from by intro z hz;have hz':ordinaryNorm K θ z<R:=show z∈{z|ordinaryNorm K θ z<R} from hEq ▸ hz;exact hz'.le) (isClosed_le hN continuous_const) hz
    · intro hz
      by_cases hlt:ordinaryNorm K θ z<R
      · exact subset_closure (hEq.symm ▸ hlt)
      · exact frontier_subset_closure (hFrEq.symm ▸ hCeq.symm ▸ le_antisymm hz (not_lt.1 hlt))
  have hCj:TauCeti.IsJordanCurve C:=(TauCeti.isJordanCurve_sphere (0:ℂ) (by linarith:R>0)).image
    (E.phi_diff.continuousOn.mono (fun w hw=>by change 1<‖w‖;rw[mem_sphere_zero_iff_norm.1 hw];exact hR))
    (fun u hu v hv he=>by
      have hu':u∈exterior:=by change 1<‖u‖;rw[mem_sphere_zero_iff_norm.1 hu];exact hR
      have hv':v∈exterior:=by change 1<‖v‖;rw[mem_sphere_zero_iff_norm.1 hv];exact hR
      rw[←E.left _ hu',←E.left _ hv',he])
  have hDb:IsBounded D:=(ordinaryNorm_closed_sublevel_bounded hK E hKn.choose_spec hR.le).subset
    (by intro z hz;have hz':ordinaryNorm K θ z<R:=show z∈{z|ordinaryNorm K θ z<R} from hEq ▸ hz;exact hz'.le)
  exact ⟨⟨hDo,⟨hKn.mono hKD,hDc⟩,hDb,hFrEq.symm ▸ hCj⟩,hKD,hCl,hFrEq⟩

theorem actual_round_centered_coordinates {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(hKc:IsPreconnected K){a:ℂ}(ha:a∈K)
    (E:ExteriorPair K φ θ){R:ℝ}(hR:1<R):
    ∃D:DiskCoordinates (roundInside K θ R),D.center=a:=by
  obtain ⟨hD,hKD,_,_⟩:=actual_round_disk_jordan hK hKc ⟨a,ha⟩ E hR
  have hJ:=hD.isJordanCurve_frontier
  have he:roundInside K θ R=TauCeti.filledHull (frontier (roundInside K θ R))\frontier (roundInside K θ R):=
    hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hD.isOpen hD.isBounded
  have hcl:closure (roundInside K θ R)=TauCeti.filledHull (frontier (roundInside K θ R)):=
    (congrArg closure he).trans hJ.closure_filledHull_sdiff
  obtain ⟨e,he0,hS,hB,hC⟩:=hJ.exists_homeomorph_image_sphere_of_mem (he ▸ hKD ha)
  exact ⟨⟨e,hB.trans he.symm,hC.trans hcl.symm,hS⟩,he0⟩

/-- A continuous outer push on the actual exterior itself. It is
the identity beyond the designated ordinary contour, stays in the
same closed equipotential disk whenever begun there, and ends on
the contour. This is the homotopy used to reconcile the centered
physical clamp with the original covering sheets. -/
theorem actual_round_exterior_push {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(E:ExteriorPair K φ θ){R:ℝ}(hR:1<R):
    let D:=roundInside K θ R
    ∃S:C(I×↥Kᶜ,↥Kᶜ),
      (∀z:↥Kᶜ,S (0,z)=z)∧
      (∀t: I,∀z:↥Kᶜ,(z:ℂ)∉D→S (t,z)=z)∧
      (∀t: I,∀z:↥Kᶜ,ordinaryNorm K θ z≤R→ ordinaryNorm K θ (S (t,z):ℂ)≤R)∧
      ∀z:↥Kᶜ,(z:ℂ)∈D→ ordinaryNorm K θ (S (1,z):ℂ)=R:=by
  let T:I×↥Kᶜ→ℂ:=fun q=>(((1-(q.1:ℝ))*‖θ q.2‖+(q.1:ℝ)*max R ‖θ q.2‖)/‖θ q.2‖:ℝ)*θ q.2
  have hn(z:↥Kᶜ):1<‖θ z‖:=E.theta_maps z.2
  have hT(q:I×↥Kᶜ):‖T q‖=(1-(q.1:ℝ))*‖θ q.2‖+(q.1:ℝ)*max R ‖θ q.2‖:=by
    have h1:0≤(1-(q.1:ℝ))*‖θ q.2‖+(q.1:ℝ)*max R ‖θ q.2‖:=
      add_nonneg (mul_nonneg (sub_nonneg.2 q.1.2.2) (norm_nonneg _)) (mul_nonneg q.1.2.1 ((norm_nonneg _).trans (le_max_right _ _)))
    have hn0:0<‖θ q.2‖:=one_pos.trans (hn _)
    dsimp[T]
    rw[norm_mul,norm_real,Real.norm_of_nonneg (div_nonneg h1 hn0.le),div_mul_cancel₀ _ hn0.ne']
  have hTE(q:I×↥Kᶜ):T q∈exterior:=by
    change 1<‖T q‖
    rw[hT]
    have hp:0≤(q.1:ℝ)*(max R ‖θ q.2‖-‖θ q.2‖):=mul_nonneg q.1.2.1 (sub_nonneg.2 (le_max_right _ _))
    nlinarith [hn q.2]
  have hθc:Continuous (fun q:I×↥Kᶜ=>θ q.2):=
    (continuousOn_iff_continuous_restrict.mp E.theta_diff.continuousOn).comp continuous_snd
  have hTc:Continuous T:=by
    dsimp[T]
    have hcc:Continuous (fun q:I×↥Kᶜ=>(q.1:ℝ)):=continuous_subtype_val.comp continuous_fst
    have hd:Continuous (fun q:I×↥Kᶜ=>((1-(q.1:ℝ))*‖θ q.2‖+(q.1:ℝ)*max R ‖θ q.2‖)/‖θ q.2‖):=
      (((continuous_const.sub hcc).mul hθc.norm).add (hcc.mul (continuous_const.max hθc.norm))).div hθc.norm
       (fun q=>ne_of_gt (one_pos.trans (hn _)))
    exact (Complex.continuous_ofReal.comp hd).mul hθc
  let S:C(I×↥Kᶜ,↥Kᶜ):=⟨fun q=>⟨φ (T q),E.phi_maps (hTE q)⟩,
    (E.phi_diff.continuousOn.comp_continuous hTc hTE).subtype_mk _⟩
  have hN(t:I)(z:↥Kᶜ):ordinaryNorm K θ (S (t,z):ℂ)=‖T (t,z)‖:=by
    change ordinaryNorm K θ (φ (T (t,z)))=_
    rw[ordinaryNorm,if_neg (E.phi_maps (hTE _)),E.left _ (hTE _)]
  refine ⟨S,?_,?_,?_,?_⟩
  · intro z;apply Subtype.ext
    change φ (T (0,z))=z
    rw[show T (0,z)=θ z by simp[T,(one_pos.trans (hn z)).ne'],E.right _ z.2]
  · intro t z hz
    have hh:R≤‖θ z‖:=not_lt.1 (fun ht=>hz (Or.inr ⟨z.2,ht⟩))
    apply Subtype.ext
    change φ (T (t,z))=z
    rw[show T (t,z)=θ z by
      dsimp[T];rw[max_eq_right hh,show (1-(t:ℝ))*‖θ z‖+(t:ℝ)*‖θ z‖=‖θ z‖ by ring,div_self (one_pos.trans (hn z)).ne',ofReal_one,one_mul],
      E.right _ z.2]
  · intro t z hz
    have hh:‖θ z‖≤R:=by simpa [ordinaryNorm,show (z:ℂ)∉K from z.2] using hz
    rw[hN,hT,max_eq_left hh]
    nlinarith [mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 hh)]
  · intro z hz
    have hh:‖θ z‖<R:=by
      rcases hz with h|h
      · exact False.elim (z.2 h)
      · exact h.2
    rw[hN,hT,max_eq_left hh.le]
    simp

end GeneralMultibrot.ActualDLOldHoleClamp
