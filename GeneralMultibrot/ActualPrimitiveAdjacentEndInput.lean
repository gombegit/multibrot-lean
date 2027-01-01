/- Literal old source end inputs for the adjacent inverse comparison.
Actual approach to the compact core is used directly: no landing
point, locally connected boundary, or inverse homotopy properness
assumption. -/
module
public import GeneralMultibrot.ActualPrimitiveAdjacentCoreTrack
public import GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
@[expose] public section
noncomputable section
open Set Topology Function Filter Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitivePeripheralCompressedSystem
open GeneralMultibrot.ActualPrimitivePeripheralLowNeighborhood
open GeneralMultibrot.ActualPrimitivePeripheralPhysicalTrack
open GeneralMultibrot.ActualPrimitiveAdjacentCoreTrack
namespace GeneralMultibrot.ActualPrimitiveAdjacentEndInput
set_option maxHeartbeats 2600000
local notation "B₁"=>ball (0:ℂ) 1

def Near (w:J→ℂ)(K:Set ℂ):Prop:=∀V:Set ℂ,IsOpen V→K⊆V→
    ∃δ>0,∀t:J,(t:ℝ)<δ→w t∈V

structure EndInput {n:ℕ}(X₀ X₁:Set ℂ)(E:Fin n→ℂ≃ₜℂ)(w:J→ℂ)
    (f₀ f₁:ℂ→ℂ)(k:Fin n) where
  K:Set ℂ
  U:Set ℂ
  D':Set ℂ
  compact:IsCompact K
  connected:IsPreconnected K
  full:IsPreconnected Kᶜ
  nontriv:K.Nontrivial
  Uopen:IsOpen U
  KU:K⊆U
  UX:U\K⊆X₁
  avoid:Disjoint K X₀
  near:Near w K
  oldEnd:EndTo K (disk E k) f₀
  fineEnd:EndTo K D' f₁
  fineCase:(∃j,D'=disk E j)∨∃A:ℂ≃ₜℂ,∃r>0,D'⊆A ''ball 0 r∧A ''ball 0 r⊆ext E

/-- A genuine new center closed disk disjoint from all old disks
has a small topological disk neighborhood entirely in the old
exterior. The physical partition provides exactly that disjointness. -/
theorem actual_new_center_disk_neighborhood {n:ℕ}(D:Fin n→Set ℂ)(hD:∀i,IsCompact (D i))
    (A:ℂ≃ₜℂ)(hAvoid:∀i,Disjoint (A ''closedBall 0 1) (D i)):
    ∃r>1,A ''closedBall 0 1⊆A ''ball 0 r∧A ''ball 0 r⊆(⋃i,D i)ᶜ:=by
  let Y:=(⋃i,D i)ᶜ
  have hYo:IsOpen Y:=(isClosed_iUnion_of_finite fun i=>(hD i).isClosed).isOpen_compl
  have hK:A ''closedBall (0:ℂ) 1⊆Y:=by
    intro z hz
    intro he
    obtain ⟨i,hi⟩:=mem_iUnion.mp he
    exact disjoint_left.1 (hAvoid i) hz hi
  have hSub:closedBall (0:ℂ) 1⊆A⁻¹'Y:=fun z hz=>hK (mem_image_of_mem A hz)
  obtain ⟨δ,hδ,hδS⟩:=(isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open
    (hYo.preimage A.continuous) hSub
  refine ⟨1+δ/2,by linarith, image_mono (fun z hz=>mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp hz).trans_lt (by linarith))),?_⟩
  rintro z ⟨u,hu,rfl⟩
  apply hδS
  rw [thickening_closedBall hδ zero_le_one]
  exact ball_subset_ball (by linarith : 1+δ/2≤δ+1) hu

/-- Uniform actual radial approach in the marked center chart
follows from EndTo and actual compact approach of the source. -/
theorem actual_mapped_norm_near {n:ℕ}(E:Fin n→ℂ≃ₜℂ)(k:Fin n)
    {K X:Set ℂ}{w:J→ℂ}(hNear:Near w K)(hw:∀t,w t∈X)(hKX:Disjoint K X)
    {f:ℂ→ℂ}(hEnd:EndTo K (disk E k) f):
    ∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖(E k).symm (f (w t))‖<1+ε:=by
  intro ε hε
  let O:=E k ''ball (0:ℂ) (1+ε)
  have hO:IsOpen O:=(E k).isOpenMap _ isOpen_ball
  have hKO:disk E k⊆O:=image_mono (fun z hz=>mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp hz).trans_lt (by linarith)))
  obtain ⟨V,hV,hKV,hMaps⟩:=hEnd O hO hKO
  obtain ⟨δ,hδ,hW⟩:=hNear V hV hKV
  refine ⟨δ,hδ,fun t ht=>?_⟩
  have hh:f (w t)∈O:=hMaps ⟨hW t ht,fun h=>disjoint_left.1 hKX h (hw t)⟩
  obtain ⟨z,hz,he⟩:=hh
  rw [←he,Homeomorph.symm_apply_apply]
  exact mem_ball_zero_iff.mp hz

variable {n:ℕ}(E:Fin n→ℂ≃ₜℂ)(O:Fin n→Set ℂ)
variable {P:Option (Fin n)→ℂ→ℂ}{h:Option (Fin n)→ℝ}
variable (H:Sys (physicalDomain B₁ (fun i=>C ''disk E i)) (physicalF B₁ (fun i=>C ''disk E i)) P h)
variable (hY:IsOpen (physicalDomain B₁ (fun i=>C ''disk E i)))(Lo:∀i,Low (disk E) (P:=P) (h:=h) i (O i))
variable {X₀ X₁:Set ℂ}(hX:X₁⊆X₀)
variable {A:ℝ × ℂ→ℂ}(hAc:ContinuousOn A (Icc 0 1 ×ˢX₁))(hA:MapsTo A (Icc 0 1 ×ˢX₁) (ext E))
variable {f₀ f₁ g₀:ℂ→ℂ}(hf₀:∀z∈X₁,A (0,z)=f₀ z)(hf₁:∀z∈X₁,A (1,z)=f₁ z)
variable (hg₀:ContinuousOn g₀ (ext E))(hgMap:MapsTo g₀ (ext E) X₀)(hgInv:∀z∈X₀,g₀ (f₀ z)=z)
variable (w:J→ℂ)(hw:∀t,w t∈X₁){k:Fin n}(S:EndInput X₀ X₁ E w f₀ f₁ k)

include H hY Lo hX hAc hA hf₀ hf₁ hg₀ hgMap hgInv hw in
theorem actual_ready_marked_end:
    S.D'=disk E k∧
    (∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖(E k).symm (f₀ (w t))‖<1+ε)∧
    (∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖(E k).symm (f₁ (w t))‖<1+ε)∧
    ∃δ>0,∀t:J,(t:ℝ)<δ→TrackHom (ext E) (O k) (fun s=>A ((s:ℝ),w t)):=by
  obtain ⟨V,hV,hKV,hTrack⟩:=actual_adjacent_core_track (disk E) O H hY Lo hX S.compact S.connected
    S.full S.nontriv S.KU S.Uopen S.UX S.avoid hAc hA hf₀ hf₁ hg₀ hgMap hgInv
    S.oldEnd S.fineEnd S.fineCase
  obtain ⟨δ,hδ,hW⟩:=S.near V hV hKV
  have hWV(t:J)(ht:(t:ℝ)<δ):w t∈V\S.K:=
    ⟨hW t ht,fun he=>disjoint_left.1 S.avoid he (hX (hw t))⟩
  let τ:J:=⟨min 1 δ/2,by positivity,by linarith [min_le_left (1:ℝ) δ]⟩
  have hτ:(τ:ℝ)<δ:=by dsimp [τ];linarith [min_le_right (1:ℝ) δ]
  have he:S.D'=disk E k:=(hTrack _ (hWV τ hτ)).2.1
  have hFine:EndTo S.K (disk E k) f₁:=he ▸ S.fineEnd
  exact ⟨he,actual_mapped_norm_near E k S.near (fun t=>hX (hw t)) S.avoid S.oldEnd,
    actual_mapped_norm_near E k S.near (fun t=>hX (hw t)) S.avoid hFine,
    δ,hδ,fun t ht=>(hTrack _ (hWV t ht)).2.2⟩

end GeneralMultibrot.ActualPrimitiveAdjacentEndInput
#print axioms GeneralMultibrot.ActualPrimitiveAdjacentEndInput.actual_ready_marked_end
