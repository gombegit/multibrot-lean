/- Actual adjacent inverse marking end preservation. A new finer
center hole cannot receive an older source end: a true small source
generator has nonzero winding and its terminal image would contract in
a physical new-hole disk in the older complement. For two older holes,
the actual canonical normalizer proves equality and the original
endpoint motion is relatively homotopic to a path in the prescribed
physical old-end neighborhood. -/
module
public import GeneralMultibrot.ActualPrimitivePeripheralPhysicalTrack
public import GeneralMultibrot.ActualPrimitiveInverseOrdinaryHomotopy
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.AnnularMarking (WindingWitness)
open GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.ActualPrimitivePeripheralLoopLift
open GeneralMultibrot.ActualPrimitivePeripheralCompressedSystem
open GeneralMultibrot.ActualPrimitivePeripheralLowNeighborhood
open GeneralMultibrot.ActualPrimitiveSmallPeripheralLoop
open GeneralMultibrot.ActualPrimitivePeripheralEssentialTerminal
open GeneralMultibrot.ActualPrimitivePeripheralPhysicalSquare
open GeneralMultibrot.ActualPrimitivePeripheralPhysicalTrack
namespace GeneralMultibrot.ActualPrimitiveAdjacentCoreTrack
set_option maxHeartbeats 3500000
local notation "I₀"=>unitInterval
local notation "B"=>ball (0:ℂ) 1

variable {n:ℕ}(D O:Fin n→Set ℂ)
variable {P:Option (Fin n)→ℂ→ℂ}{h:Option (Fin n)→ℝ}
variable (H:Sys (physicalDomain B (fun i=>C ''D i)) (physicalF B (fun i=>C ''D i)) P h)(hY:IsOpen (physicalDomain B (fun i=>C ''D i)))
variable (Lo:∀i,Low D (P:=P) (h:=h) i (O i))

variable {X₀ X₁ K U D':Set ℂ}
variable (hX:X₁⊆X₀)(hK:IsCompact K)(hConn:IsPreconnected K)(hFull:IsPreconnected Kᶜ)
variable (hNon:K.Nontrivial)(hKU:K⊆U)(hU:IsOpen U)(hUX:U\K⊆X₁)
variable (hKX:Disjoint K X₀)
variable {A:ℝ × ℂ→ℂ}(hAc:ContinuousOn A (Icc 0 1 ×ˢX₁))
variable (hA:MapsTo A (Icc 0 1 ×ˢX₁) ((⋃i,D i)ᶜ))
variable {f₀ f₁ g₀:ℂ→ℂ}(hf₀:∀z∈X₁,A (0,z)=f₀ z)(hf₁:∀z∈X₁,A (1,z)=f₁ z)
variable (hg₀:ContinuousOn g₀ ((⋃i,D i)ᶜ))(hgMap:MapsTo g₀ ((⋃i,D i)ᶜ) X₀)
variable (hgInv:∀z∈X₀,g₀ (f₀ z)=z)
variable {i:Fin n}(hEnd₀:EndTo K (D i) f₀)(hEnd₁:EndTo K D' f₁)

include hK hConn hFull hNon hKU hU hUX hEnd₀ hEnd₁ in
theorem actual_joint_loop_window {V₀ V₁:Set ℂ}
    (hV₀:IsOpen V₀)(hDV₀:D i⊆V₀)(hV₁:IsOpen V₁)(hDV₁:D'⊆V₁):
    ∃V:Set ℂ,IsOpen V∧K⊆V∧∀x∈V\K,∃l:C(I₀,ℂ),
      l 0=x∧l 1=x∧(∀t,l t∈X₁)∧
      (∀t,f₀ (l t)∈V₀)∧(∀t,f₁ (l t)∈V₁)∧
      ∀q∈K,∃L:ℝ→ℂ,WindingWitness (extI l) q 1 L:=by
  obtain ⟨U₀,hU₀,hKU₀,hM₀⟩:=hEnd₀ V₀ hV₀ hDV₀
  obtain ⟨U₁,hU₁,hKU₁,hM₁⟩:=hEnd₁ V₁ hV₁ hDV₁
  obtain ⟨V,hV,hKV,hLoop⟩:=actual_small_peripheral_loop hK hConn hFull hNon
    ((hU.inter hU₀).inter hU₁) (fun x hx=>⟨⟨hKU hx,hKU₀ hx⟩,hKU₁ hx⟩)
  refine ⟨V,hV,hKV,?_⟩
  intro x hx
  obtain ⟨l,h0,h1,hl,hW⟩:=hLoop x hx
  exact ⟨l,h0,h1,fun t=>hUX ⟨(hl t).1.1.1,(hl t).2⟩,
    fun t=>hM₀ ⟨(hl t).1.1.2,(hl t).2⟩,
    fun t=>hM₁ ⟨(hl t).1.2,(hl t).2⟩,hW⟩

include H hY Lo hX hK hConn hFull hNon hKU hU hUX hKX hAc hA hf₀ hf₁ hg₀ hgMap hgInv hEnd₀ hEnd₁ in
theorem actual_adjacent_core_track
    (hCase:(∃j,D'=D j)∨∃J:ℂ≃ₜℂ,∃r>0,D'⊆J ''ball 0 r∧J ''ball 0 r⊆((⋃i,D i)ᶜ)):
    ∃V:Set ℂ,IsOpen V∧K⊆V∧∀x∈V\K,
      x∈X₁∧D'=D i∧TrackHom ((⋃i,D i)ᶜ) (O i) (fun s=>A ((s:ℝ),x)):=by
  rcases hCase with ⟨j,hj⟩|⟨J,r,hr,hD'J,hJY⟩
  · obtain ⟨V,hV,hKV,hWindow⟩:=actual_joint_loop_window D hK hConn hFull hNon hKU hU hUX
      hEnd₀ hEnd₁ (Lo i).openV (Lo i).coreV (Lo j).openV (by rw [hj];exact (Lo j).coreV)
    refine ⟨V,hV,hKV,?_⟩
    intro x hx
    obtain ⟨l,hl0,hl1,hlX,hlM₀,hlM₁,hW⟩:=hWindow x hx
    have hxX:x∈X₁:=hl0 ▸ hlX 0
    obtain ⟨q,hq⟩:=hNon.nonempty
    obtain ⟨L,hL⟩:=hW q hq
    have hqX:q∉X₀:=fun h=>disjoint_left.mp hKX hq h
    obtain ⟨G,hGt,hG,hLoop,hEss⟩:=actual_essential_compressed_square D hX hAc hA hf₀
      hg₀ hgMap hgInv l hlX (hl1.trans hl0.symm) hqX hL
    have hG₀(t:I₀):G (0,t)∈P (some i) ''S (Lo i).δ:=by
      rw [hGt]
      change C (A (0,l t))∈_
      rw [hf₀ _ (hlX t)]
      exact (Lo i).onto _ ⟨hlM₀ t,by rw [←hf₀ _ (hlX t)];exact hA ⟨by simp,(hlX t)⟩⟩
    have hG₁(t:I₀):G (1,t)∈P (some j) ''S (Lo j).δ:=by
      rw [hGt]
      change C (A (1,l t))∈_
      rw [hf₁ _ (hlX t)]
      exact (Lo j).onto _ ⟨hlM₁ t,by rw [←hf₁ _ (hlX t)];exact hA ⟨by simp,(hlX t)⟩⟩
    obtain ⟨hij,hT⟩:=actual_peripheral_physical_track D O H hY Lo G hG hLoop hEss
      hG₀ hG₁ (fun s=>A ((s:ℝ),x)) (fun s=>by rw [hGt,hl0])
    exact ⟨hxX,hj.trans (congrArg D hij.symm),hT⟩
  · have hJo:IsOpen (J ''ball (0:ℂ) r):=J.isOpenMap _ isOpen_ball
    obtain ⟨V,hV,hKV,hWindow⟩:=actual_joint_loop_window D hK hConn hFull hNon hKU hU hUX
      hEnd₀ hEnd₁ (Lo i).openV (Lo i).coreV hJo hD'J
    refine ⟨V,hV,hKV,?_⟩
    intro x hx
    obtain ⟨l,hl0,hl1,hlX,hlM₀,hlM₁,hW⟩:=hWindow x hx
    obtain ⟨q,hq⟩:=hNon.nonempty
    obtain ⟨L,hL⟩:=hW q hq
    have hqX:q∉X₀:=fun h=>disjoint_left.mp hKX hq h
    obtain ⟨G,hGt,hG,hLoop,hEss⟩:=actual_essential_compressed_square D hX hAc hA hf₀
      hg₀ hgMap hgInv l hlX (hl1.trans hl0.symm) hqX hL
    let b:C(I₀,ℂ):=⟨fun t=>A (1,l t),hAc.comp_continuous
      (continuous_const.prodMk l.continuous) (fun t=>⟨by simp,hlX t⟩)⟩
    have hbJ(t:I₀):b t∈J ''ball 0 r:=by change A (1,l t)∈_;rw [hf₁ _ (hlX t)];exact hlM₁ t
    have hbLoop:b 1=b 0:=by change A (1,l 1)=A (1,l 0);rw [hl1,hl0]
    obtain ⟨y,hCon⟩:=actual_disk_loop_contracts J hr hJY hbJ hbLoop
    have hComp:MapsTo C ((⋃i,D i)ᶜ) (physicalDomain B (fun i=>C ''D i)):=fun z hz=>(actual_compressed_exterior D z).mp hz
    have hEq(t:I₀):(G.curry 1) t=C (b t):=hGt 1 t
    have Hc:LoopHom (physicalDomain B (fun i=>C ''D i)) (G.curry 1) (ContinuousMap.const I₀ (C y)):=
      actual_loopHom_map hCon C_cont.continuousOn hComp hEq (fun _=>rfl)
    exact False.elim (hEss ⟨C y,Hc⟩)

end GeneralMultibrot.ActualPrimitiveAdjacentCoreTrack
#print axioms GeneralMultibrot.ActualPrimitiveAdjacentCoreTrack.actual_adjacent_core_track
