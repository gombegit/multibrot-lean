/- The actual matched physical β source half belongs to the
SAME original complete relative dynamic open host as the
target half, including every positive interior point. Use
the whole-period complete-cut nesting in the actual normalized
lag model (not clipped annular cut invariance). -/
module
public import GeneralMultibrot.ActualDLH4PeriodicFineWholeHost
public import GeneralMultibrot.ActualDLH4FatReferenceHalfActual
public import GeneralMultibrot.ActualALLagEmbeddedTransport
@[expose] public section
open Set Function Topology Complex unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualOldStarCells
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
local notation "p" => towerPeriod 1 T'.relative (i+1)
local notation "n" => towerPeriod base T.q (j+1)
local notation "J" => A.support.J
local notation "g" => criticalIter d A.support.a

theorem actual_H4_relative_matched_source_half_host (s:ℕ)(k:Fin p)
    {x y β:ℂ}(Γ:Path x β)(Λ:Path y β)
    (hx:x∈(J).symm ''cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample k))
    (hy:y∈(J).symm ''cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample k))
    (hDisk:∀t:I,Γ t∈lagPhysicalDisk A (s*p))
    (hRet:∀t:I,((criticalIter d c)^[n*(s*p)]) (Γ t)=Λ t)
    (hΛ:∀t∈Ioo (0:I) 1,Λ t∈(J).symm ''cell d hd A.support.a (M.Z i).X
      (lagModelHeight A) ((M.Z i).cell.sample k)):
    ∀t∈Ioo (0:I) 1,Γ t∈(J).symm ''cell d hd A.support.a (M.Z i).X
      (lagModelHeight A) ((M.Z i).cell.sample k):=by
  let Ω:=cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample k)
  let Γm:=J∘Γ
  let K:=Γm '' Ico (0:I) 1
  have hConn:IsPreconnected K:=isPreconnected_Ico.image Γm
    ((J).continuous.comp Γ.continuous).continuousOn
  have hxK:J x∈K:=⟨0,⟨le_rfl,by norm_num⟩,by simp [Γm]⟩
  have hxΩ:J x∈Ω:=by obtain ⟨z,hz,he⟩:=hx;rw [←he,(J).apply_symm_apply];exact hz
  have hConj:∀z∈lagPhysicalDisk A (s*p),J ((criticalIter d c)^[n*(s*p)] z)=g^[s*p] (J z):=by
    simpa only [Nat.zero_add] using (actual_lag_disk_return A 0 (s*p)).2
  have hKMap:MapsTo (g^[s*p]) K Ω:=by
    rintro _ ⟨t,ht,rfl⟩
    change g^[s*p] (J (Γ t))∈Ω
    rw [←hConj _ (hDisk t),hRet]
    have hΛΩ:Λ t∈(J).symm ''Ω:=by
      by_cases h:t=0
      · rwa [h,Λ.source]
      · exact hΛ t ⟨lt_of_le_of_ne ht.1 (Ne.symm h),ht.2⟩
    obtain ⟨w,hw,he⟩:=hΛΩ
    rw [←he,(J).apply_symm_apply]
    exact hw
  have hWhole:K⊆Ω:=actual_H4_inflated_compact_original_host (M.Z i).cell A.support.ha
    (lagModelHeight_pos A) k s hConn hxK hxΩ subset_rfl hKMap
  intro t ht
  exact ⟨J (Γ t),hWhole ⟨t,⟨ht.1.le,ht.2⟩,rfl⟩,(J).symm_apply_apply _⟩

end GeneralMultibrot.ActualALMeasuredSelection
