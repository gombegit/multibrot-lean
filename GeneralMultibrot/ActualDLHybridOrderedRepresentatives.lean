/- Genuine normalized hybrid transfer of all marked ordinary global
phase labels preserves exactly the circular order, including
distinct landing vertices. Normalize physical representatives in
one turn after a designated true anchor and compare the two turns.
No independent tuning substitution. -/
module
public import GeneralMultibrot.ActualAKLSGlobalHybridCircularLabels
public import GeneralMultibrot.ActualDLGlobalizeLocalUnivalent
public import GeneralMultibrot.CanonicalOrdinaryCircleIntervals
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex Bornology
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualAKLSGlobalHybridCircularLabels GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.ActualDLHybridOrderedRepresentatives
set_option maxHeartbeats 1600000

/-- Integer deck representatives of the actual physical ray labels
can be chosen in their anchored turn with precisely the same
strict order as the true intrinsic labels supplied by the hybrid
phase limit theorem. -/
theorem actual_hybrid_ordered_representatives {d:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈multibrotSet d)
    {K:Set ℂ}(hK:K⊆filledJuliaSet d c)
    {J:ℂ→ℂ}(hJ:IsHomeomorph J)(hImg:J ''K=filledJuliaSet d a)
    {α:ℂ}(hα:α≠0)(hInf:Tendsto (fun z:ℂ=>J z/z) (cobounded ℂ) (𝓝 α))
    {ι:Type*}(i₀:ι)(A C:ι→ℝ)
    (hA:Injective (fun i=>phaseAngle (A i)))(hC:Injective (fun i=>phaseAngle (C i)))
    (hCI:∀i,C i∈Ico (C i₀) (C i₀+1))
    (hLim:∀i,Tendsto (fun t=>globalPhi d hd a
      (J (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle (A i)) t))) (𝓝[>]0) (𝓝 (phaseAngle (C i)))):
    ∃B:ι→ℝ,(∀i,∃m:ℤ,B i=A i+m)∧
      B i₀=A i₀∧(∀i,B i∈Ico (A i₀) (A i₀+1))∧
      ∀i j,B i<B j↔C i<C j:=by
  classical
  choose m hm hm' using fun i=>normalize_angle_interval (A i₀) (A i)
  let B:ι→ℝ:=fun i=>A i+m i
  have hBI(i:ι):B i∈Ico (A i₀) (A i₀+1):=⟨hm i,hm' i⟩
  have hBP(i:ι):phaseAngle (B i)=phaseAngle (A i):=phaseAngle_add_int _ _
  have hBIj:Injective (fun i=>phaseAngle (B i)):=fun i j he=>hA ((hBP i).symm.trans (he.trans (hBP j)))
  have hB0:B i₀=A i₀:=by
    have h1:(0:ℝ)≤m i₀:=by have h: A i₀≤A i₀+m i₀:=(hBI i₀).1;linarith
    have h2:(m i₀:ℝ)<1:=by have h:A i₀+m i₀<A i₀+1:=(hBI i₀).2;linarith
    have h1':(0:ℤ)≤m i₀:=by exact_mod_cast h1
    have h2':m i₀<1:=by exact_mod_cast h2
    have he:m i₀=0:=by omega
    simp[B,he]
  have hLim':∀i,Tendsto (fun t=>globalPhi d hd a
      (J (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle (B i)) t))) (𝓝[>]0) (𝓝 (phaseAngle (C i))):=by
    intro i;rw[hBP];exact hLim i
  obtain ⟨L,hLP,hLO⟩:=actual_global_hybrid_circular_labels hd hc ha hK hJ hImg hα hInf B (fun i=>phaseAngle (C i))
    hBIj hC (fun i=>norm_phaseAngle _) hLim'
  have hLI(i:ι):L i∈Ico (L i₀) (L i₀+1):=by
    by_cases he:i=i₀
    · rw[he];simp
    · have hBneq:B i≠B i₀:=fun he'=>he (hBIj (congrArg phaseAngle he'))
      have h0:B i₀<B i:=lt_of_le_of_ne (hB0.symm ▸ (hBI i).1) (Ne.symm hBneq)
      have h1:B i<B i₀+1:=hB0.symm ▸ (hBI i).2
      have hh:=hLO i₀ i h0 h1
      exact ⟨hh.1.le,hh.2⟩
  obtain ⟨n,hn⟩:=phaseAngle_eq_iff.1 (hLP i₀)
  have hNorm(i:ι):L i=C i+n:=by
    obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 (hLP i)
    have hLI':L i-C i₀-n∈Ico (0:ℝ) 1:=by
      have h:=hLI i
      rw[hn] at h
      constructor <;> linarith[h.1,h.2]
    have hCI':C i-C i₀∈Ico (0:ℝ) 1:=by
      have h:=hCI i
      constructor <;> linarith[h.1,h.2]
    have hZ1:(-1:ℝ)<(j:ℝ)-n:=by linarith[hLI'.1,hLI'.2,hCI'.1,hCI'.2,hj]
    have hZ2:(j:ℝ)-n<1:=by linarith[hLI'.1,hLI'.2,hCI'.1,hCI'.2,hj]
    have h1:(-1:ℤ)<j-n:=by exact_mod_cast hZ1
    have h2:j-n<(1:ℤ):=by exact_mod_cast hZ2
    have he:j=n:=by omega
    rwa[he] at hj
  refine ⟨B,fun i=>⟨m i,rfl⟩,hB0,hBI,fun i j=>?_⟩
  constructor
  · intro hij
    have h1:B j<B i+1:=(hBI j).2.trans_le (by linarith[(hBI i).1])
    have hh: L i<L j:=(hLO i j hij h1).1
    rw[hNorm,hNorm] at hh;linarith
  · intro hij
    by_contra! hno
    rcases lt_or_eq_of_le hno with hlt|he
    · have h1:B i<B j+1:=(hBI i).2.trans_le (by linarith[(hBI j).1])
      have hh:L j<L i:=(hLO j i hlt h1).1
      rw[hNorm,hNorm] at hh;linarith
    · have hh:i=j:=hBIj (congrArg phaseAngle he.symm)
      exact hij.ne (congrArg C hh)

end GeneralMultibrot.ActualDLHybridOrderedRepresentatives
