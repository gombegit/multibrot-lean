/- The near-chart scalar is the ACTUAL sup norm of the normalized
return difference on one fixed compact disk, not an arbitrary
continuous proxy. Its parameter continuity holds away from A=0. -/
module
public import GeneralMultibrot.ActualPrimitiveOOWeakClosure
public import Mathlib.Topology.ContinuousMap.Compact
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveWeakFrameTrap
namespace GeneralMultibrot.ActualPrimitiveChartNorm
set_option autoImplicit false
set_option maxHeartbeats 3200000

def chartDifference (d p:ℕ)(A:ℂ→ℂ)(g:ℂ→ℂ)(C:Set ℂ)
    (hg:ContinuousOn g C)(c:ℂ):C(↥C,ℂ):=
  ⟨fun z=>normalizedReturn d p A c z-g z,
    (continuous_const.mul ((continuous_orbitPoint_joint d p).comp
      (continuous_const.prodMk (continuous_subtype_val.div_const _)))).sub hg.restrict⟩

def chartNorm (d p:ℕ)(A:ℂ→ℂ)(g:ℂ→ℂ)(C:Set ℂ)
    (hC:IsCompact C)(hg:ContinuousOn g C)(c:ℂ):ℝ:=
  letI:CompactSpace C:=isCompact_iff_compactSpace.1 hC
  ‖chartDifference d p A g C hg c‖

theorem actual_chart_norm_continuousAt (d p:ℕ)(A:ℂ→ℂ)(hA:Continuous A)
    (g:ℂ→ℂ)(C:Set ℂ)(hC:IsCompact C)(hg:ContinuousOn g C)
    {c:ℂ}(hc:A c≠0):ContinuousAt (chartNorm d p A g C hC hg) c:=by
  letI:CompactSpace C:=isCompact_iff_compactSpace.1 hC
  let P:Set ℂ:={c|A c≠0}
  have hPo:IsOpen P:=(isClosed_eq hA continuous_const).isOpen_compl
  have hAp:∀x:↥P,A x≠0:=fun x=>x.property
  let F:C(↥P×↥C,ℂ):=⟨fun q=>normalizedReturn d p A q.1 q.2-g q.2,by
    have hF:Continuous (fun q:↥P×↥C=>A q.1):=
      hA.comp (continuous_subtype_val.comp continuous_fst)
    have hZ:Continuous (fun q:↥P×↥C=>(q.2:ℂ)):=continuous_subtype_val.comp continuous_snd
    have hDiv:=hZ.div hF (fun q=>hAp q.1)
    have hRet:Continuous (fun q:↥P×↥C=>(criticalIter d q.1)^[p] (q.2/A q.1)):=
      (continuous_orbitPoint_joint d p).comp ((continuous_subtype_val.comp continuous_fst).prodMk hDiv)
    exact (hF.mul hRet).sub (hg.restrict.comp continuous_snd)⟩
  have hN:Continuous (fun x:↥P=>‖F.curry x‖):=F.curry.continuous.norm
  have hEq:(fun x:↥P=>chartNorm d p A g C hC hg x)=fun x:↥P=>‖F.curry x‖:=by
    funext x
    unfold chartNorm
    congr 1
  have hOn:ContinuousOn (chartNorm d p A g C hC hg) P:=
    continuousOn_iff_continuous_restrict.2 (by
      change Continuous (fun x : ↥P => chartNorm d p A g C hC hg x)
      rw [hEq]
      exact hN)
  exact hOn.continuousAt (hPo.mem_nhds hc)

/-- A true closed scalar bound is exactly the closed uniform
distance bound on the same compact chart. -/
theorem actual_chart_norm_pointwise (d p:ℕ)(A:ℂ→ℂ)(g:ℂ→ℂ)
    (C:Set ℂ)(hC:IsCompact C)(hg:ContinuousOn g C)
    (c:ℂ){R:ℝ}(hR:0≤R):
    chartNorm d p A g C hC hg c≤R ↔
      ∀z∈C,dist (normalizedReturn d p A c z) (g z)≤R:=by
  letI:CompactSpace C:=isCompact_iff_compactSpace.1 hC
  change ‖chartDifference d p A g C hg c‖≤R ↔ _
  rw[ContinuousMap.norm_le _ hR]
  constructor
  · intro h z hz
    simpa only [dist_eq_norm] using! h ⟨z,hz⟩
  · intro h z
    simpa only [dist_eq_norm] using! h z z.property

/-- Produces precisely the hChart input of actual_weak_of_OO_closure
from the fixed genuine model trap and TRUE scalar chart norm. -/
theorem actual_chart_norm_keeps_fixed_trap (d p:ℕ)(A:ℂ→ℂ)
    {g:ℂ→ℂ}{Q W H:Set ℂ}
    (hQ:IsOpen Q)(hW:IsOpen W)(hH:IsOpen H)
    (hWc:IsCompact (closure W))(hHc:IsCompact (closure H))
    (hHW:closure H⊆W)(h0:(0:ℂ)∈H)(hg0:g 0∈H)
    (hg:ContinuousOn g (closure W))(hMap:MapsTo g (closure H) Q)
    (hFr:MapsTo g (frontier W) (closure Q)ᶜ):
    ∃R>0,∀c:ℂ,chartNorm d p A g (closure W) hWc hg c≤R→
      normalizedReturn d p A c 0∈H∧
      MapsTo (normalizedReturn d p A c) H Q∧
      ∀z∈frontier W,normalizedReturn d p A c z∉Q:=by
  obtain ⟨R,hR,hTrap⟩:=actual_fixed_trap_robust (G:=g) hQ hW hH hWc hHc hHW h0 hg0 hg hMap hFr
  exact ⟨R,hR,fun c hc=>hTrap (normalizedReturn d p A c)
    ((actual_chart_norm_pointwise d p A g (closure W) hWc hg c hR.le).1 hc)⟩

end GeneralMultibrot.ActualPrimitiveChartNorm
