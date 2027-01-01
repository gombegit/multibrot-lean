/- Each genuinely paired original dividing vertex requires only
ONE retained common actual ray. The complete finite eventual ray
families of that same pair then agree from the ORIGINAL
Indistinguishable hypothesis. No normalized parameter fiber is
used and bounds on eventual periods are explicit. -/
module
public import GeneralMultibrot.ActualFiniteCutRationalLamination
public import GeneralMultibrot.CanonicalActualFiniteRayMarks
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualFiniteCutRationalLamination GeneralMultibrot.ActualFiniteCutPeriodicLamination
open GeneralMultibrot.ActualEventualPhaseForbidden
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2800000

theorem actual_original_complete_paired_vertex_phases {d m n:ℕ}(hd:2≤d)(hn:0<n)
    {a b x y u₀:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (h₀:u₀∈eventualPhaseSet d m n)
    (hA:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u₀) (𝓝[>]0) (𝓝 x))
    (hB:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u₀) (𝓝[>]0) (𝓝 y))
    (hAllA:∀u:ℂ,‖u‖=1→Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 x)→
      u∈eventualPhaseSet d m n)
    (hAllB:∀u:ℂ,‖u‖=1→Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>]0) (𝓝 y)→
      u∈eventualPhaseSet d m n):
    {u:ℂ|‖u‖=1∧Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 x)}=
    {u:ℂ|‖u‖=1∧Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>]0) (𝓝 y)}:=by
  ext u
  constructor
  · rintro ⟨hu,hU⟩
    obtain ⟨z,hz,hz'⟩:=(actual_eventual_lamination_of_indistinguishable hd hn
      (hAllA u hu hU) h₀ ha hb hCut).1 ⟨x,hU,hA⟩
    exact ⟨hu,(tendsto_nhds_unique hz' hB) ▸ hz⟩
  · rintro ⟨hu,hU⟩
    obtain ⟨z,hz,hz'⟩:=(actual_eventual_lamination_of_indistinguishable hd hn
      (hAllB u hu hU) h₀ ha hb hCut).2 ⟨y,hU,hB⟩
    exact ⟨hu,(tendsto_nhds_unique hz' hA) ▸ hz⟩

theorem actual_original_complete_paired_ray_family {d m n:ℕ}(hd:2≤d)(hn:0<n)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    {ι:Type*}(x y u:ι→ℂ)
    (hU:∀i,u i∈eventualPhaseSet d m n)
    (hA:∀i,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (u i)) (𝓝[>]0) (𝓝 (x i)))
    (hB:∀i,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (u i)) (𝓝[>]0) (𝓝 (y i)))
    (hAllA:∀i v,‖v‖=1→Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>]0) (𝓝 (x i))→
      v∈eventualPhaseSet d m n)
    (hAllB:∀i v,‖v‖=1→Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b v) (𝓝[>]0) (𝓝 (y i))→
      v∈eventualPhaseSet d m n):
    Prod.fst '' actualRayLandingPairs hd a (range x)=
      Prod.fst '' actualRayLandingPairs hd b (range y)∧
      (∀i j,x i=x j↔y i=y j):=by
  have hEq(i:ι):=actual_original_complete_paired_vertex_phases hd hn ha hb hCut
    (hU i) (hA i) (hB i) (hAllA i) (hAllB i)
  constructor
  · ext v
    constructor
    · rintro ⟨⟨w,z⟩,⟨hw,⟨i,rfl⟩,hL⟩,rfl⟩
      have h: w∈{v:ℂ|‖v‖=1∧Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>]0) (𝓝 (x i))}:=⟨hw,hL⟩
      obtain ⟨hv,hV⟩:=hEq i ▸ h
      exact ⟨(w,y i),⟨hv,mem_range_self i,hV⟩,rfl⟩
    · rintro ⟨⟨w,z⟩,⟨hw,⟨i,rfl⟩,hL⟩,rfl⟩
      have h: w∈{v:ℂ|‖v‖=1∧Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b v) (𝓝[>]0) (𝓝 (y i))}:=⟨hw,hL⟩
      obtain ⟨hv,hV⟩:=(hEq i).symm ▸ h
      exact ⟨(w,x i),⟨hv,mem_range_self i,hV⟩,rfl⟩
  · intro i j
    constructor
    · intro he
      obtain ⟨z,hz,hz'⟩:=(actual_eventual_lamination_of_indistinguishable hd hn
        (hU i) (hU j) ha hb hCut).1 ⟨x i,hA i,he.symm ▸ hA j⟩
      exact (tendsto_nhds_unique (hB i) hz).trans (tendsto_nhds_unique hz' (hB j))
    · intro he
      obtain ⟨z,hz,hz'⟩:=(actual_eventual_lamination_of_indistinguishable hd hn
        (hU i) (hU j) ha hb hCut).2 ⟨y i,hB i,he.symm ▸ hB j⟩
      exact (tendsto_nhds_unique (hA i) hz).trans (tendsto_nhds_unique hz' (hA j))

end GeneralMultibrot.ActualNormalizedFilledEnd
