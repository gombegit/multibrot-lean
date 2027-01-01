/- Exact noncritical inverse digit via actual physical gate. A
connected reference path reaching the upper cap makes the enlarged
outside-sector component full. A single old-ray sample fixes the
inverse branch on the entire outside angular strip. -/
module
public import GeneralMultibrot.ActualNarrowGate
public import GeneralMultibrot.ActualNarrowRawFiberCount
public import GeneralMultibrot.ActualPreimageFullness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowRawFiberCount GeneralMultibrot.ActualBackwardSectorChain
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRawTargetCap
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
namespace GeneralMultibrot.ActualNarrowGateDigit
set_option maxHeartbeats 1800000

/-- Fixed upper Green sublevels are physically bounded. -/
lemma green_sublevel_bounded {d:ℕ}(hd:2≤d)(c:ℂ)(H:ℝ):Bornology.IsBounded {z:ℂ|greenPotential d c z<H}:=by
  refine isBounded_iff_forall_norm_le.2 ⟨Real.exp (H+Real.log (1+‖c‖)),?_⟩
  intro z hz
  change greenPotential d c z < H at hz
  have h:=greenPotential_error d hd c z
  have hlog:logPlus z≤H+Real.log (1+‖c‖):=by linarith [le_abs_self (logPlus z-greenPotential d c z)]
  have hn:0<(max (1:ℝ) ‖z‖):=zero_lt_one.trans_le (le_max_left _ _)
  change Real.log (max 1 ‖z‖)≤_ at hlog
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp hn).1 hlog)

/-- On the physical complement of a reference gate joined to the upper
cap, any two intersecting connected sets are contained in one full open
bounded component. This applies to the raw earlier component and the
entire outside characteristic angular band. -/
theorem full_target_around_gate {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d){P W B:Set ℂ}{H:ℝ}
    (hH:0 < H)(hP:IsClosed P)(hPc:IsPreconnected P)(hcP:c∈P)
    (hPH:∃u∈P,H≤greenPotential d c u)
    (hWc:IsPreconnected W)(hBc:IsPreconnected B)(hMeet:(W∩B).Nonempty)
    (hW:W⊆({z:ℂ|greenPotential d c z<H}\P))(hB:B⊆({z:ℂ|greenPotential d c z<H}\P)):
    ∃T:Set ℂ,IsOpen T∧IsPreconnected T∧Bornology.IsBounded T∧IsPreconnected Tᶜ∧c∉T∧W⊆T∧B⊆T:=by
  let Ω:={z:ℂ|greenPotential d c z<H}\P
  have hΩo:IsOpen Ω:= (isOpen_lt ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const).sdiff hP
  have hΩb:Bornology.IsBounded Ω:=(green_sublevel_bounded hd c H).subset sdiff_subset
  have hΩf:IsPreconnected Ωᶜ:=by
    have he:Ωᶜ=P∪{z:ℂ|H≤greenPotential d c z}:=by
      ext z
      change (¬ (greenPotential d c z < H ∧ z ∉ P)) ↔ (z ∈ P ∨ H≤greenPotential d c z)
      push_neg
      by_cases hz:z∈P <;> simp [hz, not_lt]
    rw [he]
    obtain ⟨z,hz,hG⟩:=hPH
    exact IsPreconnected.union z hz hG hPc (actual_closed_cap_preconnected hd hc hH)
  obtain ⟨x,hxW,hxB⟩:=hMeet
  let T:=connectedComponentIn Ω x
  have hTsub:T⊆Ω:=connectedComponentIn_subset _ _
  have hTb:Bornology.IsBounded T:=hΩb.subset hTsub
  have hTf:IsPreconnected Tᶜ:=open_preimage_component_full (F:=id) continuous_id IsOpenMap.id hΩo hΩb hΩf hTb
  exact ⟨T,hΩo.connectedComponentIn,isPreconnected_connectedComponentIn,hTb,hTf,
    fun h=> (hTsub h).2 hcP,hWc.subset_connectedComponentIn hxW hW,hBc.subset_connectedComponentIn hxB hB⟩

def outsideBand {d:ℕ}(hd:2≤d)(c:ℂ)(A B H:ℝ):Set ℂ:=
  physicalStrip hd c '' (Ioo (0:ℝ) H ×ˢ Ioo B (A+1))

/-- The physical outside band is genuinely connected and can all be
included in the full target around the actual gate. -/
theorem actual_outside_band_target {d:ℕ}(hd:2≤d){c q:ℂ}(hc:c∈multibrotSet d){A B H:ℝ}
    (hAB:A < B)(hB1:B < A+1)(hH:0 < H)
    (hA:Tendsto (fun s=>physicalStrip hd c (s,A)) (𝓝[>]0) (𝓝 q))
    (hB:Tendsto (fun s=>physicalStrip hd c (s,B)) (𝓝[>]0) (𝓝 q))
    {P W:Set ℂ}(hP:IsCompact P)(hPc:IsPreconnected P)(hcP:c∈P)
    (hPH:physicalStrip hd c (H,(A+B)/2)∈P)
    (hPS:P⊆connectedComponentIn (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ (physicalStrip hd c (1,(A+B)/2)))
    (hWc:IsPreconnected W)(hGate:Disjoint P W)(hWH:∀z∈W,greenPotential d c z<H)
    (hMeet:(W∩outsideBand hd c A B H).Nonempty):
    ∃T:Set ℂ,IsOpen T∧IsPreconnected T∧Bornology.IsBounded T∧IsPreconnected Tᶜ∧c∉T∧W⊆T∧outsideBand hd c A B H⊆T:=by
  obtain ⟨_,_,hDis,_,_,hExt⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hA hB
  have hBc:IsPreconnected (outsideBand hd c A B H):=(isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    ((continuousOn_physicalStrip hd hc).mono (fun _ h=>h.1.1))
  have hW:W⊆({z:ℂ|greenPotential d c z<H}\P):=fun z hz=>⟨hWH z hz,fun hp=>disjoint_left.1 hGate hp hz⟩
  have hBand:outsideBand hd c A B H⊆({z:ℂ|greenPotential d c z<H}\P):=by
    rintro z ⟨u,hU,rfl⟩
    refine ⟨?_,?_⟩
    · change greenPotential d c (physicalStrip hd c u) < H
      rw [physicalStrip_green hd hc hU.1.1];exact hU.1.2
    · intro hp
      exact disjoint_left.1 hDis (hPS hp) (hExt ⟨u,⟨hU.1.1,hU.2⟩,rfl⟩)
  exact full_target_around_gate hd hc hH hP.isClosed hPc hcP
    ⟨_,hPH,by rw [physicalStrip_green hd hc (q:=(H,(A+B)/2)) hH]⟩ hWc hBc hMeet hW hBand

/-- A single inverse digit is fixed by one actual physical old-ray
sample. For any point of the outside strip whose original high sample
lies in W, its corresponding lifted sample lies in U, and conversely.
No continuous logarithm or cut normalization is assumed. -/
theorem actual_gate_inverse_digit {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {T W U:Set ℂ}(hTo:IsOpen T)(hTc:IsPreconnected T)(hTb:Bornology.IsBounded T)(hTf:IsPreconnected Tᶜ)(hcT:c∉T)
    (hWT:W⊆T)(hUc:IsPreconnected U)(hMap:criticalIter d c '' U=W)
    {A B H:ℝ}(hBand:outsideBand hd c A B H⊆T){j:ℤ}
    {s₀ θ₀:ℝ}(hs₀:s₀∈Ioo 0 H)(hθ₀:θ₀∈Ioo B (A+1))
    (hSeed:physicalStrip hd c (s₀/d,(θ₀+j)/d)∈U):
    InjOn (criticalIter d c) U ∧ ∀{s θ:ℝ},s∈Ioo 0 H → θ∈Ioo B (A+1) →
      (physicalStrip hd c (s/d,(θ+j)/d)∈U↔physicalStrip hd c (s,θ)∈W):=by
  let f:=criticalIter d c
  let x:=physicalStrip hd c (s₀/d,(θ₀+j)/d)
  let D:=connectedComponentIn (f⁻¹' T) x
  have hd0:0 < (d:ℝ):=by positivity
  have hMapStrip(s θ:ℝ)(hs:0 < s):f (physicalStrip hd c (s/d,(θ+j)/d))=physicalStrip hd c (s,θ):=by
    dsimp only [f]
    rw [physicalStrip_map hd hc (q:=(s/d,(θ+j)/d)) (div_pos hs hd0)]
    apply (physicalStrip_fibers hd hc (q:=((d:ℝ)*(s/d),(d:ℝ)*((θ+j)/d))) (q':=(s,θ)) (mul_pos hd0 (div_pos hs hd0)) hs).2
    refine ⟨by dsimp;field_simp,⟨-j,?_⟩⟩
    dsimp;push_cast;field_simp;ring
  have hUsub:U⊆f⁻¹' T:=fun z hz=>hWT (hMap ▸ mem_image_of_mem f hz)
  have hUD:U⊆D:=hUc.subset_connectedComponentIn hSeed hUsub
  have hxT:f x∈T:=hUsub hSeed
  have hInj:InjOn f D:=(noncritical_component_bijective hd c hTo hTc hTb hTf hcT hxT).injOn
  let E:=Ioo (0:ℝ) H ×ˢ Ioo B (A+1)
  let lift:ℝ × ℝ → ℂ:=fun v=>physicalStrip hd c (v.1/d,(v.2+j)/d)
  have hLcont:ContinuousOn lift E:=by
    have h1:Continuous (fun v:ℝ × ℝ=>(v.1/(d:ℝ),(v.2+j)/(d:ℝ))):=by fun_prop
    exact (continuousOn_physicalStrip hd hc).comp h1.continuousOn (fun v hv=>by change 0 < v.1/d;exact div_pos hv.1.1 hd0)
  have hLc:IsPreconnected (lift '' E):=(isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hLcont
  have hLm:lift '' E⊆f⁻¹' T:=by
    rintro _ ⟨v,hv,rfl⟩
    change f (physicalStrip hd c (v.1/d,(v.2+j)/d))∈T
    rw [hMapStrip _ _ hv.1.1]
    exact hBand ⟨v,hv,rfl⟩
  have hLD:lift '' E⊆D:=hLc.subset_connectedComponentIn ⟨(s₀,θ₀),⟨hs₀,hθ₀⟩,rfl⟩ hLm
  refine ⟨hInj.mono hUD,?_⟩
  intro s θ hs hθ
  constructor
  · intro h
    have he:=mem_image_of_mem f h
    rw [hMap,hMapStrip _ _ hs.1] at he
    exact he
  · intro h
    rw [←hMap] at h
    obtain ⟨w,hw,hFw⟩:=h
    have hLiftD:physicalStrip hd c (s/d,(θ+j)/d)∈D:=hLD ⟨(s,θ),⟨hs,hθ⟩,rfl⟩
    have he:=hInj (hUD hw) hLiftD (hFw.trans (hMapStrip _ _ hs.1).symm)
    exact he ▸ hw

end GeneralMultibrot.ActualNarrowGateDigit
