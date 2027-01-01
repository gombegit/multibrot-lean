/- The same literal physical fine chain, once chosen in each
actual coarse piece, yields the shared τ and its uniform Bp.
The last path is separately chosen with the same fine chart.
No homotopy is used to transfer hyperbolic length. -/
module
public import GeneralMultibrot.ActualB13LiteralCoarsePathProducer
@[expose] public section
noncomputable section
open Set Metric Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPrimitiveRoundHost
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualB10BoundedPathClass
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 8500000

def actualFineLiteralPiece
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (χ:∀n,Fin (T.p n)→ℂ≃ₜℂ)(l:ℕ)(r Λ:ℝ)(n:ℕ)(v:Fin (T.p (n+l))):Set ℂ:=
  {z:ℂ|Λ*‖χ n (T.residue n l v 0) z‖<r∧
    ∀w:Fin (T.p (n+l)),T.residue n l w 0=T.residue n l v 0→1/r<‖χ (n+l) w z‖}

theorem actual_literal_coarse_middle_path_family
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx θ Cref:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))(hK:0≤Kshift)
    (Q:∀n i,LocalStrips T n i θ Cref)
    (l:ℕ)(hl:0<l)
    (χ:∀n,Fin (T.p n)→ℂ≃ₜℂ)
    {r Λ Rχ r₀ ya ye yO yI Lb:ℝ}
    (hΛ:0<Λ)(hr:0<r)(hR:0<Rχ)
    (hya:0<ya)(hye:0<ye)
    (hYa:heightRadius ya=Rχ/Λ)(hYe:heightRadius ye=Rχ)
    (h0a:r₀≤heightRadius ya)(h0e:r₀≤heightRadius ye)
    (hO:heightRadius yO≤Rχ*(r/Λ))(hI:Rχ*(1/r)<heightRadius yI)
    (hχ:∀n i z,z∉T.K n i → r₀≤‖T.θ n i z‖→χ n i z=T.θ n i z/(Rχ:ℂ))
    (hParent:∀n i,{z:ℂ|‖χ n i z‖<r/Λ}=ActualCircleEnergySeparation.roundInside (T.K n i) (T.θ n i) (Rχ*(r/Λ)))
    (hChild:∀n i,{z:ℂ|‖χ n i z‖≤1/r}=ActualPrimitiveRoundHost.closedOrdinaryDisk (T.K n i) (T.θ n i) (Rχ*(1/r)))
    (h:ℕ→ℝ)(hh:∀t,h t∈Ioo 0 θ)(hh0:h 0=ya)(hhl:h l=ye)
    (hChoose:∀(O:∀n:ℕ,Fin (T.p (n+l))→Set ℂ),
      (∀n v,descendantPiece T n l v (heightRadius yO) (heightRadius yI)⊆O n v)→
      ∃τ:∀n:ℕ,Fin (T.p (n+l))→ℕ→ℝ→ℂ,
        ∀n v t,t<l→
          let U:=actualNativeDeparture R hK (v.val%T.p (n+t+1)) (n+t)
          let W:=Q (n+t) (T.residue n l v t)
          let j:=actualChildOrdinal T (n+t) (T.residue n l v (t+1))
          Pth 𝔻 (W.oldLift U.label ((h t:ℂ)*I+U.shift))
            (W.childLift j ((h (t+1):ℂ)*I)) (τ n v t)∧
          Bp (O n v) Lb (W.Φ∘τ n v t)):
    ∃f:∀n:ℕ,Fin (T.p (n+l))→ℕ→ℝ→ℂ,
    ∃τ:ℕ→ℕ→ℝ→ℂ,
      (∀n v t,t<l→
        let U:=actualNativeDeparture R hK (v.val%T.p (n+t+1)) (n+t)
        let W:=Q (n+t) (T.residue n l v t)
        let a:=actualChildOrdinal T (n+t) (T.residue n l v (t+1))
        Pth 𝔻 (W.oldLift U.label ((h t:ℂ)*I+U.shift))
          (W.childLift a ((h (t+1):ℂ)*I)) (f n v t)∧
        Bp (actualFineLiteralPiece T χ l r Λ n v) Lb (W.Φ∘f n v t))∧
      (∀j k,
        let n:=l*j
        let v:=actualPhysicalBlockDescendant T n l k
        τ j k=concatenate (ordinaryPx (T.φ n (T.residue n l v 0)) ((h 0:ℂ)*I))
          (fun t=>(Q (n+t) (T.residue n l v t)).Φ∘f n v t) l)∧
      (∀j k,
        let i:=k%T.p (l*j)
        let v:=k%T.p (l*(j+1))
        let O:=actualSideChartChildPiece T.p l (actualCoarseχ T χ l) r Λ j i
        FullPath O ((actualCoarseχ T χ l j i).symm (1/(Λ:ℂ)))
          ((actualCoarseχ T χ l (j+1) v).symm 1) (τ j k)∧
        Bp O ((l:ℝ)*Lb) (τ j k))∧
      (∀j k κ,k%T.p (l*(j+1))=κ%T.p (l*(j+1))→τ j k=τ j κ):=by
  classical
  -- Ask the actual fine producer to construct Bp IN the final
  -- literal chart piece, at all levels, including nonsampled ones.
  let O:=actualFineLiteralPiece T χ l r Λ
  obtain ⟨τ,hτ⟩:=hChoose O (fun n v=>actual_descendant_piece_sub_literal_χ_piece T χ n l v
    hΛ hr hO hI (hParent _ _) (hChild _))
  let Γ:=fun n κ=>
    let v:=actualPhysicalBlockDescendant T n l κ
    concatenate (ordinaryPx (T.φ n (T.residue n l v 0)) ((h 0:ℂ)*I))
      (fun t=>(Q (n+t) (T.residue n l v t)).Φ∘τ n v t) l
  have hΓ(n:ℕ):=(actual_shared_bounded_block_concatenation R hK Q n l hl h hh (τ n) (O n)
    (fun v t ht=>hτ n v t ht))
  refine ⟨τ,fun j k=>Γ (l*j) k,hτ,fun j k=>rfl,?_,?_⟩
  · intro j k i v P
    let a:=actualPhysicalBlockDescendant T (l*j) l k
    have he:l*(j+1)=l*j+l:=Nat.mul_succ l j
    have hi : i < T.p (l*j) := Nat.mod_lt k (T.p_pos _)
    have hA0:T.residue (l*j) l a 0=actualTowerIndex T (l*j) i:=by
      apply Fin.ext
      simp only[Tower.residue,actualTowerIndex,Nat.add_zero,Nat.mod_eq_of_lt hi]
      exact Nat.mod_mod_of_dvd k (tower_period_dvd T (l*j) l)
    have hA:O (l*j) a=P:=by
      ext z
      change (Λ*‖χ (l*j) (T.residue (l*j) l a 0) z‖<r∧
        ∀w:Fin (T.p (l*j+l)),T.residue (l*j) l w 0=T.residue (l*j) l a 0→1/r<‖χ (l*j+l) w z‖)↔
        (Λ*‖actualCoarseχ T χ l j i z‖<r∧∀i'<T.p (l*(j+1)),i'%T.p (l*j)=i→
          1/r<‖actualCoarseχ T χ l (j+1) i' z‖)
      rw[hA0]
      refine ⟨fun H=>⟨H.1,?_⟩,fun H=>⟨H.1,?_⟩⟩
      · intro w hw hp
        let w':Fin (T.p (l*j+l)):=⟨w,he ▸ hw⟩
        have hV:T.residue (l*j) l w' 0=actualTowerIndex T (l*j) i:=Fin.ext
          (by simpa only[actualTowerIndex,Tower.residue,Nat.add_zero,Nat.mod_eq_of_lt hi,w'] using hp)
        have H':=H.2 w' hV
        unfold actualCoarseχ
        rw [he, show actualTowerIndex T (l*j+l) w = w' from Fin.ext (Nat.mod_eq_of_lt w'.isLt)]
        exact H'
      · intro w hw
        have hp:w.val%T.p (l*j)=i:=by
          simpa only[Tower.residue,actualTowerIndex,Nat.add_zero,Nat.mod_eq_of_lt hi] using congrArg Fin.val hw
        have H':=H.2 w.val (he.symm ▸ w.isLt) hp
        unfold actualCoarseχ at H'
        rw [he, actual_TowerIndex_val] at H'
        exact H'
    obtain ⟨hP,hB⟩:=(hΓ (l*j)).1 k
    change Pth (O (l*j) a) _ _ (Γ (l*j) k) at hP
    have hStart:=actual_ordinary_metric_rim_point (T.exterior (l*j) (T.residue (l*j) l a 0))
      (χ (l*j) (T.residue (l*j) l a 0)) hR hya h0a (hχ _ _)
    have hEnd:=actual_ordinary_metric_rim_point (T.exterior (l*j+l) a) (χ (l*j+l) a) hR hye h0e (hχ _ _)
    have hA1:actualTowerIndex T (l*j+l) (k%T.p (l*j+l))=a:=Fin.ext (Nat.mod_mod _ _)
    have hx:((heightRadius ya:ℂ)/(Rχ:ℂ))=1/(Λ:ℂ):=by rw[hYa,Complex.ofReal_div];field_simp
    have hy:((heightRadius ye:ℂ)/(Rχ:ℂ))=1:=by rw[hYe];field_simp
    rw[hx] at hStart
    rw[hy] at hEnd
    rw[hh0,hhl,←hStart,←hEnd] at hP
    have hP':FullPath P (Γ (l*j) k 0) (Γ (l*j) k 1) (Γ (l*j) k):=
      ⟨hP.1,hP.2.1.mono_right hA.subset,rfl,rfl⟩
    refine ⟨?_,?_⟩
    · refine ⟨hP'.1,hP'.2.1,?_,?_⟩
      · simpa only[actualCoarseχ,←hA0] using hP.2.2.1
      · dsimp only [actualCoarseχ,v]
        rw [he,hA1]
        exact hP.2.2.2
    · exact hA ▸ hB
  · intro j k κ he
    exact (hΓ (l*j)).2 k κ (by simpa only[Nat.mul_succ] using he)

end GeneralMultibrot.ActualNormalizedFilledEnd
