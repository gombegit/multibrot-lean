/-  The finite all-depth auxiliary reference words use the literal
ranked bridges of the common-angle metric stages, with actual
divisor addresses. Their whole comparison comes from the single
registered F. A fixed E terminal connector is attached only at
the chosen horizon, after its comparison was extracted from the
separate exact forward family. -/
module
public import GeneralMultibrot.ActualB13ActualChildAddress
public import GeneralMultibrot.ActualB13FixedEExtractTerminalClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 8000000

def actualCommonStageBridgePath {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{n:ℕ}{A:ℝ}(R:CommonAngleNativeRankStage X Emax Kshift n A)
    (κ:Fin (T.p (n+1))):ℝ→ℂ:=
  (criticalIter d c)^[κ.val]∘actual_rank_partial_bridge R.census R.rank
    (T.cell (n+2)).y R.rectangle.base.α (1/(d:ℝ)^(T.p (n+1)))

theorem actualCommonStageBridgePath_safe
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{n:ℕ}{A:ℝ}(R:CommonAngleNativeRankStage X Emax Kshift n A)
    (κ:Fin (T.p (n+1))):
    FullPath (positivePostcritical d c)ᶜ
      (phaseDivider T n (actualChildParent T n κ))
      (phaseDivider T (n+1) κ) (actualCommonStageBridgePath R κ):=by
  have h:= (actual_common_stage_literal_bridge R (actualChildParent T n κ)
    (actualChildOrdinal T n κ)).1
  simpa only[actualChildParentOrdinal,actualCommonStageBridgePath] using h

theorem actual_one_F_all_depth_auxiliary_reference
    {d N J:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C Hlink C' Cx:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}{ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    {EmaxA KshiftA EmaxB KshiftB:ℝ}(n₀:ℕ)
    (hp:∀n,Ta.p n=Tb.p n)
    (Aa Ab:ℕ→ℕ→ℝ)
    (RA:∀n κ,CommonAngleNativeRankStage XA EmaxA KshiftA n (Aa n κ))
    (RB:∀n κ,CommonAngleNativeRankStage XB EmaxB KshiftB n (Ab n κ))
    {δ:ℝ}(hδ:0<δ)(F:ℂ≃ₜℂ)
    (hF:MapsTo F (finitePostcritical d a N)ᶜ (finitePostcritical d b N)ᶜ)
    (hOuter:∀t≥δ,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (Height Base:ℕ→ℕ→ℝ)(hHeight:∀n≤J,∀κ<Ta.p (n₀+n),δ≤Height n κ)
    (init init':ℕ→ℝ→ℂ)
    (hInit:∀κ,∀hκ:κ<Ta.p n₀,FullPath (finitePostcritical d a N)ᶜ
      (directPhysicalStrip hd a (Height 0 κ,Base 0 κ)) (phaseDivider Ta n₀ ⟨κ,hκ⟩) (init κ))
    (hInit':∀κ,∀hκ:κ<Ta.p n₀,FullPath (finitePostcritical d b N)ᶜ
      (directPhysicalStrip hd b (Height 0 κ,Base 0 κ)) (phaseDivider Tb n₀ (Fin.cast (hp n₀) ⟨κ,hκ⟩)) (init' κ))
    (hInitC:∀κ<Ta.p n₀,Lnd (finitePostcritical d b N)ᶜ (F∘init κ) (init' κ))
    {ι:Type}(X Y:ι→ℂ)(Θ:ι→ℝ)
    (hArm:∀v:ι,∀θ:ℝ,phaseAngle θ=phaseAngle (Θ v)→
      Lnd (finitePostcritical d b N)ᶜ (F∘highPhysicalArm hd a (X v) δ 0 θ)
        (highPhysicalArm hd b (Y v) δ 0 θ))
    -- This is the *same* finite original registry's full-rank and
    -- chosen-seed occurrence table; no second F is admissible.
    (hReg:∀n<J,∀κ<Ta.p (n₀+n+1),
      ∃z:ℤ,(Tb.cell (n₀+n+1)).A=(Ta.cell (n₀+n+1)).A+z∧
        (Tb.cell (n₀+n+1)).B=(Ta.cell (n₀+n+1)).B+z∧
        phaseAngle (Aa (n₀+n) κ)=phaseAngle (Ab (n₀+n) κ)∧
        (∀k,(RB (n₀+n) κ).census.Uall k=(RA (n₀+n) κ).census.Uall k+z∧
          (RB (n₀+n) κ).census.Vall k=(RA (n₀+n) κ).census.Vall k+z)∧
        ∃L R:Fin d→ι,∃u:ι,
        (∀k,X (L k)=(criticalIter d a)^[κ] ((RA (n₀+n) κ).census.v k)∧
          Y (L k)=(criticalIter d b)^[κ] ((RB (n₀+n) κ).census.v k)∧
          phaseAngle ((d:ℝ)^κ*(RA (n₀+n) κ).census.Uall k)=phaseAngle (Θ (L k)))∧
        (∀k,X (R k)=(criticalIter d a)^[κ] ((RA (n₀+n) κ).census.w k)∧
          Y (R k)=(criticalIter d b)^[κ] ((RB (n₀+n) κ).census.w k)∧
          phaseAngle ((d:ℝ)^κ*(RA (n₀+n) κ).census.Vall k)=phaseAngle (Θ (R k)))∧
        X u=(criticalIter d a)^[κ] (Ta.cell (n₀+n+2)).y∧
        Y u=(criticalIter d b)^[κ] (Tb.cell (n₀+n+2)).y∧
        phaseAngle ((d:ℝ)^κ*Aa (n₀+n) κ)=phaseAngle (Θ u)):
    let I:=fun n=>{κ:ℕ|κ<Ta.p (n₀+n)}
    let par:=fun n κ=>κ%Ta.p (n₀+n)
    let x:=fun n κ=>(criticalIter d a)^[κ] (Ta.cell (n₀+n+1)).y
    let y:=fun n κ=>(criticalIter d b)^[κ] (Tb.cell (n₀+n+1)).y
    let β:=fun n κ=>if hκ:κ<Ta.p (n₀+n+1) then
      actualCommonStageBridgePath (RA (n₀+n) κ) ⟨κ,hκ⟩ else fun _=>0
    let β':=fun n κ=>if hκ:κ<Ta.p (n₀+n+1) then
      actualCommonStageBridgePath (RB (n₀+n) κ) (Fin.cast (hp (n₀+n+1)) ⟨κ,hκ⟩) else fun _=>0
    let high:=fun n κ=>actualDirectHighAccessBridge hd a (Base (n+1) κ) (Base n (par n κ))
      (Height (n+1) κ) (Height n (par n κ))
    let high':=fun n κ=>actualDirectHighAccessBridge hd b (Base (n+1) κ) (Base n (par n κ))
      (Height (n+1) κ) (Height n (par n κ))
    let Ref:=branchedLiteralReference par init high β
    let Ref':=branchedLiteralReference par init' high' β'
    ∀n≤J,∀κ∈I n,
      FullPath (finitePostcritical d a N)ᶜ (directPhysicalStrip hd a (Height n κ,Base n κ)) (x n κ) (Ref n κ)∧
      FullPath (finitePostcritical d b N)ᶜ (directPhysicalStrip hd b (Height n κ,Base n κ)) (y n κ) (Ref' n κ)∧
      Lnd (finitePostcritical d b N)ᶜ (F∘Ref n κ) (Ref' n κ):=by
  intro I par x y β β' high high' Ref Ref'
  have hPar:∀n<J,∀κ∈I (n+1),par n κ∈I n:=
    fun n hn κ hk=>Nat.mod_lt _ (Ta.p_pos (n₀+n))
  have hβ:∀n<J,∀κ∈I (n+1),FullPath (finitePostcritical d a N)ᶜ
      (x n (par n κ)) (x (n+1) κ) (β n κ):=by
    intro n hn κ hκ
    have hκ':κ<Ta.p (n₀+n+1):=hκ
    have hs:=actualCommonStageBridgePath_safe (RA (n₀+n) κ) ⟨κ,hκ'⟩
    exact (by
      simpa only[β,dif_pos hκ',x,par,phaseDivider,actualChildParent,←Nat.add_assoc] using!
        (hs.mono (compl_subset_compl.2 (finitePostcritical_subset_positive d a N))))
  have hβ':∀n<J,∀κ∈I (n+1),FullPath (finitePostcritical d b N)ᶜ
      (y n (par n κ)) (y (n+1) κ) (β' n κ):=by
    intro n hn κ hκ
    have hκ':κ<Ta.p (n₀+n+1):=hκ
    have hs:=actualCommonStageBridgePath_safe (RB (n₀+n) κ) (Fin.cast (hp (n₀+n+1)) ⟨κ,hκ'⟩)
    exact (by
      simpa only[β',dif_pos hκ',y,par,phaseDivider,actualChildParent,Fin.val_cast,←hp (n₀+n),←Nat.add_assoc] using!
        (hs.mono (compl_subset_compl.2 (finitePostcritical_subset_positive d b N))))
  have hβC:∀n<J,∀κ∈I (n+1),Lnd (finitePostcritical d b N)ᶜ (F∘β n κ) (β' n κ):=by
    intro n hn κ hκ
    have hκ':κ<Ta.p (n₀+n+1):=hκ
    obtain ⟨z,hA,hB,hPhase,hRanks,L,R,u,hL,hR,hSeed⟩:=hReg n hn κ hκ'
    let v:Fin (Ta.p (n₀+n+1)):=⟨κ,hκ'⟩
    let v':Fin (Tb.p (n₀+n+1)):=Fin.cast (hp (n₀+n+1)) v
    let i:=actualChildParent Ta (n₀+n) v
    let j:=actualChildOrdinal Ta (n₀+n) v
    let i':=actualChildParent Tb (n₀+n) v'
    let j':=actualChildOrdinal Tb (n₀+n) v'
    have ha:Ta.child (n₀+n) i j=v:=actualChildParentOrdinal _ _ _
    have hb:Tb.child (n₀+n) i' j'=v':=actualChildParentOrdinal _ _ _
    have hAbs:(Ta.child (n₀+n) i j).val=(Tb.child (n₀+n) i' j').val:=by rw[ha,hb];rfl
    have h:=actual_common_stage_paired_literal_bridge_one_dictionary
      (RA (n₀+n) κ) (RB (n₀+n) κ) i j i' j' hAbs hPhase z hA hB hRanks hδ F hF hOuter
      X Y Θ L R u (by simpa only[ha,hb,v,v',Fin.val_cast] using hL)
      (by simpa only[ha,hb,v,v',Fin.val_cast] using hR)
      (by simpa only[ha,hb,v,v',Fin.val_cast] using hSeed) hArm
    simpa only[β,β',dif_pos hκ',actualCommonStageBridgePath,ha,hb,v,v',Fin.val_cast] using h
  exact actual_branched_literal_reference_transport hd ha.1 hb.1 hδ F hOuter I par hPar Height Base
    hHeight x y init init' β β' hInit hInit' hInitC hβ hβ' hβC

end GeneralMultibrot.ActualNormalizedFilledEnd
