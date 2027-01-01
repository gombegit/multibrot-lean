/- Genuine degree-d pullback of one proper E class. The
homotopy square avoids the critical VALUE even at its terminal
edge, because the terminal critical orbit point is distinct
from the critical value. Use the actual punctured unicritical
cover, not an arbitrary finite-sheet matching. The lifted
proper square avoids the shorter postcritical prefix, and
the endpoint is fixed by uniqueness of covering lifts. -/
module
public import GeneralMultibrot.ActualB13LandedPathClassCore
public import GeneralMultibrot.ActualB13FiniteHorizonPaths
public import GeneralMultibrot.PolynomialCovering
public import Mathlib.Topology.Homotopy.Lifting
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
set_option maxHeartbeats 4200000

theorem actual_lnd_lift_through_punctured_polynomial
    {d M:ℕ}(hd:0<d)(hM:1≤M)(b:ℂ)
    {g h:ℝ→ℂ}(hg:ContinuousOn g I₁)(hh:ContinuousOn h I₁)
    (hStart:g 0=h 0)(hEnd:criticalIter d b (g 1)≠b)
    (S:Lnd (finitePostcritical d b M)ᶜ (criticalIter d b∘g) (criticalIter d b∘h)):
    Lnd (finitePostcritical d b (M-1))ᶜ g h:=by
  let f:=criticalIter d b
  obtain ⟨A,hAc,hAm,hAe,hAf⟩:=S
  have hb:b∈finitePostcritical d b M:=by
    exact ⟨1,⟨le_rfl,hM⟩,criticalOrbit_one_of_pos hd b⟩
  have hAvoid(z:ℝ×ℝ)(hz:z∈I₁×ˢI₁):A z≠b:=by
    by_cases ht:z.2=1
    · rcases z with ⟨s,t⟩
      dsimp at ht
      subst t
      exact fun h=>(hEnd ((hAf s hz.1).2.symm.trans h))
    · exact fun h=>hAm ⟨hz.1,hz.2.1,lt_of_le_of_ne hz.2.2 ht⟩ (h.symm ▸ hb)
  have hgN(t:ℝ)(ht:t∈I₁):g t≠0:=by
    intro he
    apply hAvoid (0,t) ⟨zI,ht⟩
    rw[(hAe t ht).1]
    change f (g t)=b
    rw[he];exact criticalIter_zero hd b
  have hhN(t:ℝ)(ht:t∈I₁):h t≠0:=by
    intro he
    apply hAvoid (1,t) ⟨oI,ht⟩
    rw[(hAe t ht).2]
    change f (h t)=b
    rw[he];exact criticalIter_zero hd b
  let T:=criticalIter_punctured d b
  have cov:IsCoveringMap T:=criticalIter_punctured_isCovering d hd b
  let G:I→{z:ℂ//z≠0}:=fun t=>⟨g t,hgN _ t.2⟩
  let H:I→{z:ℂ//z≠0}:=fun t=>⟨h t,hhN _ t.2⟩
  have hG:Continuous G:=((continuousOn_iff_continuous_domRestrict.mp hg)).subtype_mk _
  have hH:Continuous H:=((continuousOn_iff_continuous_domRestrict.mp hh)).subtype_mk _
  let AA:I×I→{z:ℂ//z≠b}:=fun z=>⟨A (z.1,z.2),hAvoid _ ⟨z.1.2,z.2.2⟩⟩
  have hPair:Continuous (fun z:I×I=>((z.1:ℝ),(z.2:ℝ))):=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hAA:Continuous AA:=
    (hAc.comp_continuous hPair (fun z=>⟨z.1.2,z.2.2⟩)).subtype_mk _
  let C:C(I×I,{z:ℂ//z≠b}):=⟨AA,hAA⟩
  letI:ContractibleSpace I:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,zI⟩
  letI:LocallyPathConnectedSpace I:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  have h00:T (G 0)=C (0,0):=Subtype.ext (by exact ((hAe 0 zI).1).symm)
  obtain ⟨L,⟨hL0,hL⟩,_⟩:=cov.existsUnique_continuousMap_lifts C (0,0) (G 0) h00
  have hProject(z:I×I):f (L z:ℂ)=A (z.1,z.2):=congrArg Subtype.val (congrFun hL z)
  have hLeft:(fun t:I=>L (0,t))=G:=cov.eq_of_comp_eq
    (L.continuous.comp (continuous_const.prodMk continuous_id)) hG
    (funext fun t=>Subtype.ext ((hProject (0,t)).trans (hAe t t.2).1)) 0 hL0
  have hBottom:(fun s:I=>L (s,0))=(fun _=>G 0):=cov.eq_of_comp_eq
    (L.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
    (funext fun s=>Subtype.ext ((hProject (s,0)).trans (hAf s s.2).1)) 0 hL0
  have hRight0:L (1,0)=H 0:=(congrFun hBottom 1).trans (Subtype.ext hStart)
  have hRight:(fun t:I=>L (1,t))=H:=cov.eq_of_comp_eq
    (L.continuous.comp (continuous_const.prodMk continuous_id)) hH
    (funext fun t=>Subtype.ext ((hProject (1,t)).trans (hAe t t.2).2)) 0 hRight0
  have hTop:(fun s:I=>L (s,1))=(fun _=>G 1):=cov.eq_of_comp_eq
    (L.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
    (funext fun s=>Subtype.ext ((hProject (s,1)).trans (hAf s s.2).2)) 0 (congrFun hLeft 1)
  let L' : ℝ×ℝ→ℂ:=fun z=>if hz:z∈I₁×ˢI₁ then (L (⟨z.1,hz.1⟩,⟨z.2,hz.2⟩):ℂ) else 0
  have hL'e(z:ℝ×ℝ)(hz:z∈I₁×ˢI₁):L' z=(L (⟨z.1,hz.1⟩,⟨z.2,hz.2⟩):ℂ):=dif_pos hz
  have hL'c:ContinuousOn L' (I₁×ˢI₁):=by
    rw[continuousOn_iff_continuous_domRestrict]
    let q:↥(I₁×ˢI₁)→I×I:=fun z=>⟨⟨z.1.1,z.2.1⟩,⟨z.1.2,z.2.2⟩⟩
    have hq:Continuous q:=((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact (continuous_subtype_val.comp (L.continuous.comp hq)).congr (fun z=>(hL'e _ z.2).symm)
  refine ⟨L',hL'c,?_,?_,?_⟩
  · intro z hz
    have hz':z∈I₁×ˢI₁:=⟨hz.1,landed_sub hz.2⟩
    have hProj:f (L' z)=A z:=by rw[hL'e z hz'];exact hProject _
    rintro ⟨j,hj,he⟩
    have hBad: f (L' z)∈finitePostcritical d b M:=by
      change criticalIter d b (L' z)∈finitePostcritical d b M
      rw[←he]
      change (criticalOrbit d b j)^d+b∈finitePostcritical d b M
      rw[←criticalOrbit_succ]
      have hj' : 1≤j ∧ j≤M-1 := hj
      exact ⟨j+1,⟨by omega,by omega⟩,rfl⟩
    exact hAm hz (hProj ▸ hBad)
  · intro t ht
    constructor
    · rw[hL'e _ ⟨zI,ht⟩]
      exact congrArg Subtype.val (congrFun hLeft ⟨t,ht⟩)
    · rw[hL'e _ ⟨oI,ht⟩]
      exact congrArg Subtype.val (congrFun hRight ⟨t,ht⟩)
  · intro s hs
    constructor
    · rw[hL'e _ ⟨hs,zI⟩]
      exact congrArg Subtype.val (congrFun hBottom ⟨s,hs⟩)
    · rw[hL'e _ ⟨hs,oI⟩]
      exact congrArg Subtype.val (congrFun hTop ⟨s,hs⟩)

end GeneralMultibrot.ActualNormalizedFilledEnd
