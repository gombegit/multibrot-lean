/- Exact class-forward E comparison for the genuine chosen
seed access and its physical forward iterates. The normalized
exterior prefix is compared in class using the common real
deck, and the literal finite terminal path by the original
corresponding one-mark disk and the same patched comparison.
No pointwise normalized ray correspondence is assumed. -/
module
public import GeneralMultibrot.ActualB13CalibratedForwardArmCmp
public import GeneralMultibrot.ActualB13PatchedTerminalCellCmp
@[expose] public section
noncomputable section
open Set Topology Function Complex
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "cat"=>ActualB13LandedPathClass.join

theorem actual_calibrated_forward_E_cmp {d M j:ℕ}(hd:2≤d)
    {a b x y:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (hj:j∈Icc (1:ℕ) M)
    {R H A₀ A U:ℝ}(hR:0<R)(hH:R≤H)
    (hA:U∈landingAngles d hd a ((criticalIter d a)^[j-1] x))
    (hB:U∈landingAngles d hd b ((criticalIter d b)^[j-1] y))
    (hPhase:phaseAngle ((d:ℝ)^(j-1)*A)=phaseAngle U)
    (F:ℂ≃ₜℂ)(hMap:MapsTo F (finitePostcritical d a M)ᶜ (finitePostcritical d b M)ᶜ)
    (hMk:F (criticalOrbit d a j)=criticalOrbit d b j)
    (hOuter:∀t≥R,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (hClass:Lnd (finitePostcritical d b M)ᶜ
      (F∘highPhysicalArm hd a ((criticalIter d a)^[j-1] x) H A₀ U)
      (highPhysicalArm hd b ((criticalIter d b)^[j-1] y) H A₀ U))
    {g h:ℝ→ℂ}
    (G:LandedPath (horizonPunctures d a M)ᶜ x (criticalOrbit d a 1) g)
    (Hpath:LandedPath (horizonPunctures d b M)ᶜ y (criticalOrbit d b 1) h)
    {Ucell Vcell:Set ℂ}{b₀:ℂ}(D:DiskCoordinates Vcell b₀)(hb₀:b₀∈Vcell)(J:ℂ≃ₜℂ)
    (hB₀:J b₀=criticalOrbit d b j)
    (F₀:ℂ≃ₜℂ)(hCell:F₀ '' Ucell=J '' Vcell)
    (hG:MapsTo ((criticalIter d a)^[j-1]∘g) I₁ Ucell)
    (hH':MapsTo ((criticalIter d b)^[j-1]∘h) I₁ (J '' Vcell))
    (hFix:EqOn F F₀ (((criticalIter d a)^[j-1]∘g) '' I₁))
    (hSingle:(J '' Vcell)∩finitePostcritical d b M⊆{J b₀}):
    Lnd (finitePostcritical d b M)ᶜ
      (F∘(criticalIter d a)^[j-1]∘cat (highPhysicalArm hd a x H A₀ A) g)
      ((criticalIter d b)^[j-1]∘cat (highPhysicalArm hd b y H A₀ A) h):=by
  let i:=j-1
  let P:ℂ→ℂ:=(criticalIter d a)^[i]
  let Q:ℂ→ℂ:=(criticalIter d b)^[i]
  let r:=P∘highPhysicalArm hd a x H A₀ A
  let s:=Q∘highPhysicalArm hd b y H A₀ A
  let u:=P∘g
  let v:=Q∘h
  have hi:i<M:=by have h1:=hj.1;have h2:=hj.2;dsimp[i];omega
  have hi1:i+1=j:=by have h1:=hj.1;dsimp[i];omega
  have hPc:Continuous P:=(show Continuous (criticalIter d a) from continuous_id.pow d |>.add continuous_const).iterate _
  have hQc:Continuous Q:=(show Continuous (criticalIter d b) from continuous_id.pow d |>.add continuous_const).iterate _
  have hPmark:P (criticalOrbit d a 1)=criticalOrbit d a j:=by
    change (criticalIter d a)^[i] ((criticalIter d a)^[1] 0)=(criticalIter d a)^[j] 0
    rw[←iterate_add_apply,hi1]
  have hQmark:Q (criticalOrbit d b 1)=criticalOrbit d b j:=by
    change (criticalIter d b)^[i] ((criticalIter d b)^[1] 0)=(criticalIter d b)^[j] 0
    rw[←iterate_add_apply,hi1]
  have hGu:LandedPath (Ucell\{criticalOrbit d a j}) (P x) (criticalOrbit d a j) u:=by
    refine ⟨hPc.comp_continuousOn G.1,?_,by simp[u,Function.comp_def,G.2.2.1],
      by simp[u,Function.comp_def,G.2.2.2,hPmark]⟩
    intro t ht
    refine ⟨hG (landed_sub ht),?_⟩
    intro he
    exact horizonPunctures_iff.1 (G.2.1 ht) i hi
      ⟨j,hj,(mem_singleton_iff.1 he).symm⟩
  have hHv:LandedPath ((J '' Vcell)\{J b₀}) (Q y) (J b₀) v:=by
    refine ⟨hQc.comp_continuousOn Hpath.1,?_,by simp[v,Function.comp_def,Hpath.2.2.1],
      by simp[v,Function.comp_def,Hpath.2.2.2,hQmark,hB₀]⟩
    intro t ht
    refine ⟨hH' (landed_sub ht),?_⟩
    intro he
    exact horizonPunctures_iff.1 (Hpath.2.1 ht) i hi
      ⟨j,hj,hB₀.symm.trans (mem_singleton_iff.1 he).symm⟩
  have hArm:Lnd (finitePostcritical d b M)ᶜ (F∘r) s:=
    actual_calibrated_forward_high_arm_Cmp hd ha hb hR hH hA hB hPhase F hMap hOuter hClass
  have haEnd:F (P x)=Q y:=by
    have HH:=hArm.ends.2
    simpa[r,s,Function.comp_def,highPhysicalArm] using HH
  have hFixA:F (P x)=F₀ (P x):=by
    apply hFix
    exact ⟨0,zI,hGu.2.2.1⟩
  have hFixB:F (criticalOrbit d a j)=F₀ (criticalOrbit d a j):=by
    apply hFix
    exact ⟨1,oI,hGu.2.2.2⟩
  have hJoin:r 1=u 0:=by simp[r,u,Function.comp_def,highPhysicalArm,G.2.2.1]
  have hTail:=actual_patched_terminal_cell_Cmp D hb₀ J F₀ F hCell
    (hFixA.symm.trans haEnd) (hFixB.symm.trans (hMk.trans hB₀.symm)) hSingle hGu hHv hFix hJoin hArm
  change Lnd (finitePostcritical d b M)ᶜ (F∘P∘cat (highPhysicalArm hd a x H A₀ A) g)
    (Q∘cat (highPhysicalArm hd b y H A₀ A) h)
  rw[comp_join_eq P,comp_join_eq Q]
  exact hTail

end GeneralMultibrot.ActualNormalizedFilledEnd
