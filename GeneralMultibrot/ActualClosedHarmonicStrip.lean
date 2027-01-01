/-
Closed physical canonical annular strip with complete true boundary
limits and exact integer fibers. Harmonic crossing leaves form one
jointly continuous, pairwise disjoint physical family including both
boundary endpoints. No independent landing assumption on the chart.
-/
module
public import GeneralMultibrot.ActualLevelInnerBoundary
public import GeneralMultibrot.ActualHarmonicLeafSegments

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.ActualPhysicalAnnularWidth GeneralMultibrot.ActualAnnularMarkedInclusion
open GeneralMultibrot.ActualLevelInnerBoundary GeneralMultibrot.ActualJordanAnnularOuterLift
open GeneralMultibrot.ActualAnnularOrderedGateCuts
namespace GeneralMultibrot.ActualClosedHarmonicStrip
set_option maxHeartbeats 6000000

def closedStrip (h:ℝ):Set ℂ:={z|0≤z.re∧z.re≤h}

theorem closed_strip_extension {h:ℝ} (hh:0<h) {R:ℂ→ℂ} {Q0 Q1:ℝ→ℂ}
    (hR:ContinuousOn R (verticalStrip h)) (hQ0:Continuous Q0) (hQ1:Continuous Q1)
    (hL:∀a:ℝ,Tendsto R (𝓝[verticalStrip h] ((a:ℂ)*I)) (𝓝 (Q0 a)))
    (hH:∀a:ℝ,Tendsto R (𝓝[verticalStrip h] ((h:ℂ)+(a:ℂ)*I)) (𝓝 (Q1 a))):
    ∃ F:ℂ→ℂ,ContinuousOn F (closedStrip h)∧EqOn F R (verticalStrip h)∧
      (∀a:ℝ,F ((a:ℂ)*I)=Q0 a)∧(∀a:ℝ,F ((h:ℂ)+(a:ℂ)*I)=Q1 a):=by
  let F:ℂ→ℂ:=fun z=>if z.re=0 then Q0 z.im else if z.re=h then Q1 z.im else R z
  let L: Set ℂ:={z|z.re=0}
  let H: Set ℂ:={z|z.re=h}
  have hLc:IsClosed L:=isClosed_eq continuous_re continuous_const
  have hHc:IsClosed H:=isClosed_eq continuous_re continuous_const
  have hEq:EqOn F R (verticalStrip h):=fun z hz=>by simp [F,hz.1.ne',hz.2.ne]
  have hF0(a:ℝ):F ((a:ℂ)*I)=Q0 a:=by simp [F]
  have hF1(a:ℝ):F ((h:ℂ)+(a:ℂ)*I)=Q1 a:=by simp [F,hh.ne']
  refine ⟨F,?_,hEq,hF0,hF1⟩
  intro z hz
  have he:closedStrip h=(verticalStrip h∪L)∪H:=by
    ext x;change (0≤x.re∧x.re≤h)↔(0<x.re∧x.re<h∨x.re=0)∨x.re=h
    constructor
    · intro hx
      rcases eq_or_lt_of_le hx.1 with e|e
      · exact Or.inl (Or.inr e.symm)
      · rcases eq_or_lt_of_le hx.2 with e'|e'
        · exact Or.inr e'
        · exact Or.inl (Or.inl ⟨e,e'⟩)
    · rintro ((⟨h0,h1⟩|h0)|h1)
      · exact ⟨h0.le,h1.le⟩
      · exact ⟨h0.symm.le,h0.trans_le hh.le⟩
      · exact ⟨h1.symm ▸ hh.le,h1.le⟩
  rw [he,continuousWithinAt_union,continuousWithinAt_union]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rcases lt_or_eq_of_le hz.1 with hz0|hz0
    · rcases lt_or_eq_of_le hz.2 with hz1|hz1
      · exact (hR _ ⟨hz0,hz1⟩).congr_of_mem hEq ⟨hz0,hz1⟩
      · have e:z=(h:ℂ)+(z.im:ℂ)*I:=by apply Complex.ext <;> simp [hz1]
        have hT:=hH z.im
        rw [←e] at hT
        rw [ContinuousWithinAt,show F z=Q1 z.im by rw [e,hF1];simp]
        exact hT.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy;exact (hEq hy).symm)
    · have e:z=(z.im:ℂ)*I:=by apply Complex.ext <;> simp [hz0.symm]
      have hT:=hL z.im
      rw [←e] at hT
      rw [ContinuousWithinAt,show F z=Q0 z.im from (congrArg F e).trans (hF0 z.im)]
      exact hT.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy;exact (hEq hy).symm)
  · by_cases h:z∈L
    · have hE:EqOn F (Q0∘Complex.im) L:=fun y hy=>if_pos hy
      exact ((hQ0.comp continuous_im).continuousWithinAt : ContinuousWithinAt (Q0∘Complex.im) L z).congr_of_mem hE h
    · have hb:𝓝[L] z=⊥:=notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [hLc.closure_eq])
      rw [ContinuousWithinAt,hb];exact tendsto_bot
  · by_cases hmem:z∈H
    · have hE:EqOn F (Q1∘Complex.im) H:=by
        intro y hy
        change y.re=h at hy
        simp [F,hy,hh.ne']
      exact ((hQ1.comp continuous_im).continuousWithinAt : ContinuousWithinAt (Q1∘Complex.im) H z).congr_of_mem hE hmem
    · have hb:𝓝[H] z=⊥:=notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [hHc.closure_eq])
      rw [ContinuousWithinAt,hb];exact tendsto_bot

/-- Actual full strip extension for a Jordan outer disk and an
analytic inner level disk. Exact physical image and injectivity
modulo the designated integer deck, including both endpoints. -/
theorem actual_closed_harmonic_strip {U K U0 K0:Set ℂ} (hU:TauCeti.IsJordanDomain U)
    (hK:IsCompact K) (hKU:K⊆U) (C:RingCoordinates U K) (M:MarkedRingHeight C)
    (hU0:IsOpen U0) (hK0:IsCompact K0) (hKn:K0.Nonempty)
    (D:RingCoordinates U0 K0) (N:MarkedRingHeight D) {s:ℝ}
    (hs:0<s) (hs1:s<1) (hExact:K={z:ℂ|N.u z≤s}) :
    let R:ℂ→ℂ:=fun z=>C.P (I*z)
    ∃ F:ℂ→ℂ,ContinuousOn F (closedStrip C.h)∧EqOn F R (verticalStrip C.h)∧
      range (fun a:ℝ=>F ((a:ℂ)*I))={z:ℂ|N.u z=s}∧
      range (fun a:ℝ=>F ((C.h:ℂ)+(a:ℂ)*I))=frontier U∧
      (∀z∈closedStrip C.h,∀w∈closedStrip C.h,F z=F w↔∃n:ℤ,w=z+(n:ℂ)*I)∧
      (∀z∈closedStrip C.h,F z∈closure U):=by
  let R:ℂ→ℂ:=fun z=>C.P (I*z)
  have hh:=C.chart.af.h_pos
  obtain ⟨Q0,hQ0,hRange0,hFib0,hL,_⟩:=actual_inner_level_full_boundary hU.isOpen hK C M hU0 hK0 hKn D N hs hs1 hExact
  have hKne:K.Nonempty:=by
    obtain ⟨q,hq⟩:=hKn
    refine ⟨q,?_⟩;rw [hExact];change N.u q≤s;rw [N.low _ hq];exact hs.le
  obtain ⟨A,hAf⟩:=canonical_vertical_chart C hU.isOpen hK
  have hRs:∀y∈U\K,∃z∈verticalStrip C.h,R z=y:=by
    intro y hy
    obtain ⟨z,hz,he⟩:=C.chart.af.surj y hy
    refine ⟨-I*z,rotate_to_vertical hz,?_⟩
    change C.P (I*(-I*z))=y
    rw [show I*(-I*z)=z by linear_combination (-z)*I_sq,he]
  have hLow:∀O∈𝓝ˢ K,∃ε>0,∀z∈verticalStrip C.h,z.re<ε→R z∈O:=by
    intro O hO
    obtain ⟨ε,hε,hlo⟩:=C.chart.af.low O hO
    exact ⟨ε,hε,fun z hz hz' =>hlo _ (rotate_to_horizontal hz) (by simpa [mul_im] using hz')⟩
  obtain ⟨J⟩:=actual_jordan_outer_lift hU hK hKne hKU A hRs hAf
    (fun a ha z hz=>explicit_canonical_vertical_winding C ha hz) hLow
  obtain ⟨Q1,hQ1,hQ1m,hQ1s,hH,hFib1⟩:=actual_upper_boundary_exact_fibers hh J
  obtain ⟨F,hFc,hFE,hF0,hF1⟩:=closed_strip_extension hh A.holo.continuousOn hQ0 hQ1 hL hH
  have hQ0m(a:ℝ):Q0 a∈K:=by
    have h:=hRange0 ▸ mem_range_self a
    rw [hExact];change N.u (Q0 a)≤s;exact (show N.u (Q0 a)=s from h).le
  have hQ1out(a:ℝ):Q1 a∉U:=by
    have h:=hQ1m a
    rw [hU.isOpen.frontier_eq] at h
    exact h.2
  have hCases(z:ℂ)(hz:z∈closedStrip C.h):z.re=0∨z.re=C.h∨z∈verticalStrip C.h:=by
    rcases eq_or_lt_of_le hz.1 with e|e
    · exact Or.inl e.symm
    · rcases eq_or_lt_of_le hz.2 with e'|e'
      · exact Or.inr (Or.inl e')
      · exact Or.inr (Or.inr ⟨e,e'⟩)
  have hLowEq(z:ℂ)(hz:z.re=0):F z=Q0 z.im:=by
    have e:z=(z.im:ℂ)*I:=by apply Complex.ext <;> simp [hz]
    simpa using (congrArg F e).trans (hF0 z.im)
  have hHighEq(z:ℂ)(hz:z.re=C.h):F z=Q1 z.im:=by
    have e:z=(C.h:ℂ)+(z.im:ℂ)*I:=by apply Complex.ext <;> simp [hz]
    exact (congrArg F e).trans (hF1 z.im)
  have hLowMem(z:ℂ)(hz:z.re=0):F z∈K:=by rw [hLowEq _ hz];exact hQ0m _
  have hHighMem(z:ℂ)(hz:z.re=C.h):F z∈frontier U:=by rw [hHighEq _ hz];exact hQ1m _
  have hMidMem(z:ℂ)(hz:z∈verticalStrip C.h):F z∈U\K:=by rw [hFE hz];exact A.maps hz
  refine ⟨F,hFc,hFE,?_,?_,?_,?_⟩
  · have e:(fun a:ℝ=>F ((a:ℂ)*I))=Q0:=funext hF0
    rwa [e]
  · have e:(fun a:ℝ=>F ((C.h:ℂ)+(a:ℂ)*I))=Q1:=funext hF1
    rw [e];exact subset_antisymm (fun z ⟨a,e⟩=>e ▸ hQ1m a) (fun z hz=>hQ1s z hz)
  · intro z hz w hw
    constructor
    · intro he
      rcases hCases z hz with h0|h1|hmid <;> rcases hCases w hw with k0|k1|kmid
      · have e:Q0 z.im=Q0 w.im:=by rwa [hLowEq _ h0,hLowEq _ k0] at he
        obtain ⟨n,hn⟩:=(hFib0 _ _).1 e
        exact ⟨n,Complex.ext (by simp [h0,k0]) (by simpa [add_im,mul_im] using hn)⟩
      · exact False.elim (hQ1out w.im (hHighEq _ k1 ▸ (he ▸ hKU (hLowMem _ h0))))
      · exact False.elim ((hMidMem _ kmid).2 (he ▸ hLowMem _ h0))
      · exact False.elim (hQ1out z.im (hHighEq _ h1 ▸ (he.symm ▸ hKU (hLowMem _ k0))))
      · have e:Q1 z.im=Q1 w.im:=by rwa [hHighEq _ h1,hHighEq _ k1] at he
        obtain ⟨n,hn⟩:=(hFib1 _ _).1 e
        exact ⟨n,Complex.ext (by simp [h1,k1]) (by simpa [add_im,mul_im] using hn)⟩
      · exact False.elim (hQ1out z.im (hHighEq _ h1 ▸ (he.symm ▸ (hMidMem _ kmid).1)))
      · exact False.elim ((hMidMem _ hmid).2 (he.symm ▸ hLowMem _ k0))
      · exact False.elim (hQ1out w.im (hHighEq _ k1 ▸ (he ▸ (hMidMem _ hmid).1)))
      · rw [hFE hmid,hFE kmid] at he
        exact hAf z hmid w kmid he
    · rintro ⟨n,rfl⟩
      rcases hCases z hz with h0|h1|hmid
      · have e:(z+(n:ℂ)*I).re=0:=by simp [h0]
        rw [hLowEq _ h0,hLowEq _ e]
        exact (hFib0 _ _).2 ⟨n,by simp [add_im,mul_im]⟩
      · have e:(z+(n:ℂ)*I).re=C.h:=by simp [h1]
        rw [hHighEq _ h1,hHighEq _ e]
        exact (hFib1 _ _).2 ⟨n,by simp [add_im,mul_im]⟩
      · have e:z+(n:ℂ)*I∈verticalStrip C.h:=by simpa [verticalStrip] using hmid
        rw [hFE hmid,hFE e]
        exact (strip_period_int (P:=R) A.period hmid n).symm
  · intro z hz
    rcases hCases z hz with h0|h1|hmid
    · exact subset_closure (hKU (hLowMem _ h0))
    · exact frontier_subset_closure (hHighMem _ h1)
    · exact subset_closure (hMidMem _ hmid).1

end GeneralMultibrot.ActualClosedHarmonicStrip
