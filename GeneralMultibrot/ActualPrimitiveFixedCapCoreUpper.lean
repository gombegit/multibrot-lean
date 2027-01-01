/- Elementary actual compact-core upper transfer on a fixed physical
return cap. No hyperbolicity, model straightening continuity or local
connectivity is needed. This lets a small analytic class chart retain
all connected model compacta in the old strict Q room, once its actual
sewn proper source lies in the fixed cap. -/
module
public import GeneralMultibrot.FramedUnicriticalGerm
public import Mathlib.Topology.UniformSpace.UniformConvergence
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualPrimitiveFixedCapCoreUpper

theorem actual_trapped_core_upper_of_uniform_cap {ι:Type*}(l:Ultrafilter ι)
    {F:ι→ℂ→ℂ}{G:ℂ→ℂ}{C K:Set ℂ}(hC:IsCompact C)(hG:ContinuousOn G C)
    (hConv:TendstoUniformlyOn F G l C)
    (hK:∀z∈C,(∀k:ℕ,G^[k] z∈C)→z∈K)
    {Kj:ι→Set ℂ}(hBound:∀j,Kj j⊆C)(hInv:∀j,MapsTo (F j) (Kj j) (Kj j))
    {Q:Set ℂ}(hQ:IsOpen Q)(hKQ:K⊆Q):
    ∀ᶠ j in l,Kj j⊆Q:=by
  classical
  by_contra hNot
  have hBad:∀ᶠ j in l,¬Kj j⊆Q:=by
    apply Filter.Frequently.eventually
    simpa only[Filter.Frequently,not_not] using hNot
  have hExists(j:ι)(hj:¬Kj j⊆Q):∃z∈Kj j,z∉Q:=by
    by_contra! h
    exact hj h
  let x(j:ι):ℂ:=if hj:¬Kj j⊆Q then (hExists j hj).choose else 0
  have hxBad:∀ᶠ j in l,x j∈Kj j∧x j∉Q:=hBad.mono fun j hj=>by
    dsimp[x];rw[dif_pos hj];exact (hExists j hj).choose_spec
  obtain ⟨z,hzC,hz⟩:=hC.ultrafilter_le_nhds (l.map x)
    (le_principal_iff.2 (Ultrafilter.mem_map.2 (hxBad.mono fun j hj=>hBound j hj.1)))
  have hx : Tendsto x l (𝓝 z) := hz
  have hEv(k:ℕ):∀ᶠ j in l,(F j)^[k] (x j)∈C:=hxBad.mono fun j hj=>
    hBound j ((hInv j).iterate k hj.1)
  have hIter:∀k:ℕ,Tendsto (fun j=>(F j)^[k] (x j)) l (𝓝 (G^[k] z))∧G^[k] z∈C:=by
    intro k
    induction k with
    |zero=>exact ⟨hx,hzC⟩
    |succ k ih=>
      let w j:=(F j)^[k] (x j)
      have hGev:Tendsto (fun j=>G (w j)) l (𝓝 (G (G^[k] z))):=
        (hG _ ih.2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ih.1,hEv k⟩)
      have hFnew:Tendsto (fun j=>F j (w j)) l (𝓝 (G (G^[k] z))):=by
        rw[Metric.tendsto_nhds] at hGev ⊢
        intro ε hε
        filter_upwards[Metric.tendstoUniformlyOn_iff.1 hConv (ε/2) (half_pos hε),
          hGev (ε/2) (half_pos hε),hEv k] with j hjU hjG hjC
        exact (dist_triangle (F j (w j)) (G (w j)) _).trans_lt
          (by rw [dist_comm (F j (w j))]; linarith [hjU (w j) hjC])
      have hNext:Tendsto (fun j=>(F j)^[k+1] (x j)) l (𝓝 (G^[k+1] z)):=by
        simpa only[iterate_succ_apply'] using hFnew
      exact ⟨hNext,hC.isClosed.mem_of_tendsto hNext (hEv (k+1))⟩
  have hzK:z∈K:=hK z hzC (fun k=>(hIter k).2)
  have hzQ:∀ᶠ j in l,x j∈Q:=hx.eventually (hQ.mem_nhds (hKQ hzK))
  obtain ⟨j, hj, hjQ⟩ := (hxBad.and hzQ).exists
  exact hj.2 hjQ

end GeneralMultibrot.ActualPrimitiveFixedCapCoreUpper
