/- The exact compressed one-step physical realization in the two
chosen actual embedded lag disks. The inclusion (NOT proper
return) is compared using a SINGLE actual common earlier cap
anchor, never the false assumption that the whole inflated cap
maps into the earlier compact. The return uses its genuine
d-cover commute. Every physical subset of each actual compact
has exact contact reflection. Source recovery pending checking. -/
module
public import GeneralMultibrot.ActualALLagH1ModelRegistry
public import GeneralMultibrot.ActualALActualGateStarRepresentative
public import GeneralMultibrot.ActualALAllTimeCuspProjection

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualFilledReturnCommutation GeneralMultibrot.CanonicalCoreArea
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3400000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)

theorem actual_H4_arbitrary_lag_embedded_inclusion (t:ℕ)(L₀:LagEmbeddedDisk A 0)(Lt:LagEmbeddedDisk A t):
    MapsTo (A.time.incAt 0 t (Nat.zero_le _)).G (Lt.O A) (L₀.O A)∧
      ∀z:Lt.O A,(A.time.incAt 0 t (Nat.zero_le _)).G z=
        (L₀.homeo.symm ⟨Lt.homeo z,lag_physical_disk_nested A t (Lt.homeo z).2⟩:ℂ):=by
  classical
  let W:=A.time.incAt 0 t (Nat.zero_le _)
  let B₀:=A.time.A 0
  let B₁:=A.time.A t
  let lagDisk:=Lt.O A
  let k:lagDisk→lagPhysicalDisk A 0:=fun z=>⟨Lt.homeo z,lag_physical_disk_nested A t (Lt.homeo z).2⟩
  let f:lagDisk→ℂ:=fun z=>L₀.homeo.symm (k z)
  let F:ℂ→ℂ:=fun z=>if hz:z∈lagDisk then f ⟨z,hz⟩ else 0
  have hk:Continuous k:=(continuous_subtype_val.comp Lt.homeo.continuous).subtype_mk _
  have hf:Continuous f:=continuous_subtype_val.comp (L₀.homeo.symm.continuous.comp hk)
  have hF:ContinuousOn F lagDisk:=continuousOn_iff_continuous_domRestrict.mpr (hf.congr (fun z=>by simp [F,z.2]))
  have hFm:MapsTo F lagDisk (L₀.O A):=by
    intro z hz
    simp only [F,dif_pos hz,f]
    exact (L₀.homeo.symm (k ⟨z,hz⟩)).2
  have hRel:∀z∈lagDisk,B₀.Q (W.G z)=B₀.Q (F z):=by
    intro z hz
    rw [W.rel _ (Lt.subO A hz)]
    simp only [F,dif_pos hz]
    change B₁.Q z=B₀.Q (L₀.homeo.symm (k ⟨z,hz⟩))
    rw [←L₀.proj,L₀.homeo.apply_symm_apply]
    exact (Lt.proj ⟨z,hz⟩).symm
  obtain ⟨x,hx⟩:=(G.K_geometry 0).2.2.2.nonempty
  have hx':x∈G.K t:=G.nested_caps (by omega) hx
  let z:=B₁.H x
  have hzC:z∈B₁.C:=B₁.HC ▸ mem_image_of_mem B₁.H hx'
  have hzI:z∈lagDisk:=Lt.cap hzC
  have hWC:W.G z∈B₀.C:=W.cap (mem_image_of_mem _ hx)
  have hxQ:(Lt.homeo ⟨z,hzI⟩:ℂ)=x:=(Lt.proj _).trans (B₁.QH (B₁.KV hx'))
  have hkx:(k ⟨z,hzI⟩:ℂ)=x:=hxQ
  have hFC:F z∈B₀.C:=by
    simp only [F,dif_pos hzI]
    change (L₀.homeo.symm (k ⟨z,hzI⟩):ℂ)∈B₀.C
    rw [L₀.inverse_cap A (hkx.symm ▸ hx) (k ⟨z,hzI⟩).2,hkx]
    exact B₀.HC ▸ mem_image_of_mem _ hx
  have hEq:=actual_filled_marked_compositions_equal B₀ (Lt.connO A)
    (W.diff.continuousOn.mono (Lt.subO A)) hF
    (W.maps.mono (Lt.subO A) subset_rfl) hRel hzI hWC hFC
  refine ⟨fun z hz=>(hEq hz).symm ▸ hFm hz,fun z=>?_⟩
  rw[hEq z.property]
  simp [F,f,k,z.property]

end GeneralMultibrot.ActualALMeasuredSelection
