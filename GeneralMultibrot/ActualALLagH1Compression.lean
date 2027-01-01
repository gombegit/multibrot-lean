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
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (R:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (C₀:CoarseMarkAtlas A M R)(C₁:ArbitraryTimeFineMarkAtlas A M R 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (Z:LagH1EndAtlas A M R U C₀ C₁ L₀ L₁)

theorem actual_AL_lag_H1_compressed_inclusion:
    MapsTo (A.time.incAt 0 1 (by omega)).G (L₁.O A) (L₀.O A):=by
  classical
  let W:=A.time.incAt 0 1 (by omega)
  let B₀:=A.time.A 0
  let B₁:=A.time.A 1
  let domain:=L₁.O A
  let k:domain→lagPhysicalDisk A 0:=fun z=>⟨L₁.homeo z,lag_physical_disk_nested A 1 (L₁.homeo z).2⟩
  let f:domain→ℂ:=fun z=>L₀.homeo.symm (k z)
  let F:ℂ→ℂ:=fun z=>if hz:z∈domain then f ⟨z,hz⟩ else 0
  have hk:Continuous k:=(continuous_subtype_val.comp L₁.homeo.continuous).subtype_mk _
  have hf:Continuous f:=continuous_subtype_val.comp (L₀.homeo.symm.continuous.comp hk)
  have hF:ContinuousOn F domain:=continuousOn_iff_continuous_domRestrict.mpr (hf.congr (fun z=>by simp [F,z.2]))
  have hFm:MapsTo F domain (L₀.O A):=by
    intro z hz
    dsimp only [F]; rw [dif_pos hz]; exact (L₀.homeo.symm (k ⟨z,hz⟩)).2
  have hRel:∀z∈domain,B₀.Q (W.G z)=B₀.Q (F z):=by
    intro z hz
    dsimp only [F]
    rw [W.rel _ (L₁.subO A hz),dif_pos hz]
    change B₁.Q z=B₀.Q (L₀.homeo.symm (k ⟨z,hz⟩))
    rw [←L₀.proj,L₀.homeo.apply_symm_apply]
    exact (L₁.proj ⟨z,hz⟩).symm
  obtain ⟨x,hx⟩:=(G.K_geometry 0).2.2.2.nonempty
  have hx':x∈G.K 1:=G.nested_caps (by omega) hx
  let z:=B₁.H x
  have hzC:z∈B₁.C:=B₁.HC ▸ mem_image_of_mem B₁.H hx'
  have hzI:z∈domain:=L₁.cap hzC
  have hWC:W.G z∈B₀.C:=W.cap (mem_image_of_mem _ hx)
  have hxQ:(L₁.homeo ⟨z,hzI⟩:ℂ)=x:=(L₁.proj _).trans (B₁.QH (B₁.KV hx'))
  have hkx:(k ⟨z,hzI⟩:ℂ)=x:=hxQ
  have hFC:F z∈B₀.C:=by
    dsimp only [F]
    rw [dif_pos hzI]
    change (L₀.homeo.symm (k ⟨z,hzI⟩):ℂ)∈B₀.C
    rw [L₀.inverse_cap A (hkx.symm ▸ hx) (k ⟨z,hzI⟩).2,hkx]
    exact B₀.HC ▸ mem_image_of_mem _ hx
  have hEq:=actual_filled_marked_compositions_equal B₀ (L₁.connO A)
    (W.diff.continuousOn.mono (L₁.subO A)) hF
    (W.maps.mono (L₁.subO A) subset_rfl) hRel hzI hWC hFC
  exact fun z hz=>(hEq hz).symm ▸ hFm hz

theorem actual_AL_lag_H1_compressed_projection
    (δ:C(I,ℂ))(hδ:∀t,δ t∈L₁.O A):
    ∃γ:C(I,ℂ),
      (∀t,γ t∈lagPhysicalDisk A 1∧δ t=Z.D₁.emb (γ t)∧
        (A.time.incAt 0 1 (by omega)).G (δ t)=Z.D₀.emb (γ t)∧
        U.R.G (δ t)=Z.D₀.emb (((criticalIter d c)^[towerPeriod base T.q (j+1)*1]) (γ t)))∧
      (∀T⊆G.K 1,δ ⁻¹'((A.time.A 1).H '' T)=γ ⁻¹'T)∧
      (∀T₀⊆G.K 0,(U.R.G∘δ) ⁻¹'((A.time.A 0).H '' T₀)=
        (((criticalIter d c)^[towerPeriod base T.q (j+1)*1])∘γ) ⁻¹'T₀):=by
  let B₁:=A.time.A 1
  let B₀:=A.time.A 0
  let W:=A.time.incAt 0 1 (by omega)
  let f:=((criticalIter d c)^[towerPeriod base T.q (j+1)*1])
  let γ:C(I,ℂ):=⟨B₁.Q∘δ,continuousOn_univ.mp
    ((B₁.Qdiff.continuousOn).comp δ.continuous.continuousOn (fun t _=>L₁.subO A (hδ t)))⟩
  have hInc:=actual_AL_lag_H1_compressed_inclusion A L₀ L₁
  have hRet:MapsTo U.R.G (L₁.O A) (L₀.O A):=
    (actual_AL_lag_embedded_return_transport A 0 1 L₁ L₀ U.R).1
  have hP(t:I):γ t∈lagPhysicalDisk A 1:=L₁.bij.mapsTo (hδ t)
  have hF(t:I):f (γ t)∈lagPhysicalDisk A 0:=(actual_lag_disk_return A 0 1).1 (hP t)
  have hEmb(t:I):δ t=Z.D₁.emb (γ t):=(Z.D₁.inv _ (hδ t)).symm
  have hInc'(t:I):W.G (δ t)=Z.D₀.emb (γ t):=by
    exact (Z.D₀.inv _ (hInc (hδ t))).symm.trans (congrArg Z.D₀.emb (W.rel _ (L₁.subO A (hδ t))))
  have hRet'(t:I):U.R.G (δ t)=Z.D₀.emb (f (γ t)):=by
    exact (Z.D₀.inv _ (hRet (hδ t))).symm.trans (congrArg Z.D₀.emb (U.R.rel _ (L₁.subO A (hδ t))))
  refine ⟨γ,fun t=>⟨hP t,hEmb t,hInc' t,hRet' t⟩,?_,?_⟩
  · intro T hT
    ext t
    change δ t∈B₁.H '' T↔γ t∈T
    rw [hEmb]
    exact Z.D₁.compactMarks T hT _ (hP t)
  · intro T hT
    ext t
    change U.R.G (δ t)∈B₀.H '' T↔f (γ t)∈T
    rw [hRet']
    exact Z.D₀.compactMarks T hT _ (hF t)

end GeneralMultibrot.ActualALMeasuredSelection
