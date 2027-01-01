/- Full prescribed-height schedule of BuZ.pieces for genuine
variable-period physical flowers: early pieces are thin, late pieces
are uniformly sized in their own old ring and deep in the ancestor.
The last child radius stays above the specified excluded collar.
Only genuine B8 LocalStrips are inputs. -/
module
public import GeneralMultibrot.ActualPhaseAB10PrescribedPieces
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB10BoundedPathClass GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 7000000
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_tower_prescribed_piece_bridges_shifted_start {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R₀ γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R₀ γ)(hB:0<B)
    (hc:c∈RepellingInfinite d)(hδ:0<δ)(hR₀:1<R₀)(hγ:0<γ)
    {θ Cref Ls Kshift:ℝ}(hθ:0<θ)(hKshift:0≤Kshift)(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls):
    ∃y₁:ℝ,0<y₁∧∀ya yO yI ye:ℝ,0<ya→ya<yO→0<yI→yI<ye→yO≤y₁→ye≤y₁→
      ∃lmin:ℕ,0<lmin∧∀l≥lmin,∃h:ℕ→ℝ,∃Lb:ℝ,0≤Lb∧
        (∀m,h m∈Ioo 0 θ)∧h 0=ya∧h l=ye∧
        ∀n (a:Fin (T.p (n+l))) m, m<l→
        ∀W:LocalStrips T (n+m) (T.residue n l a m) θ Cref,
        ∀j:Fin (T.q (n+m)),T.child (n+m) (T.residue n l a m) j=T.residue n l a (m+1)→
        ∀O:Set ℂ,descendantPiece T n l a (heightRadius yO) (heightRadius yI)⊆O→
        ∀k:ℤ,|(k:ℝ)|≤Kshift→
        Br W.Φ O Lb (W.oldLift j ((h m:ℂ)*I+k)) (W.childLift j ((h (m+1):ℂ)*I)):=by
  let w:=min (3*θ/4) (Real.log R₀/(4*π))
  have hw:0<w:=lt_min (by positivity) (by positivity [Real.log_pos hR₀])
  have hwθ:w<θ:=(min_le_left _ _).trans_lt (by linarith)
  have hwR:heightRadius w<R₀:=by
    unfold heightRadius
    rw[←Real.exp_log (one_pos.trans hR₀)]
    apply Real.exp_lt_exp.2
    have H:=mul_le_mul_of_nonneg_left (min_le_right (3*θ/4) (Real.log R₀/(4*π))) Real.two_pi_pos.le
    have he:2*π*(Real.log R₀/(4*π))=Real.log R₀/2:=by field_simp <;> ring
    dsimp[w] at *
    rw[he] at H
    linarith [Real.log_pos hR₀]
  obtain ⟨tb,htb,htbB,hThinB⟩:=actual_tower_uniform_funnel_thin T M hB hc hδ hLs0 hLs hR₀
  have hBineq:(1/(16*B):ℝ)<1/(2*B):=by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    linarith
  obtain ⟨hbmax,hb0,hbθ,hBP⟩:=actual_tower_low_bridge T hB hc hθ htb (htbB.trans hBineq) hLs0 hLs (Cref:=Cref)
  let hmid:=min hbmax (w/2)
  have hm0:0<hmid:=lt_min hb0 (half_pos hw)
  have hmw:hmid<w:=(min_le_right _ _).trans_lt (half_lt_self hw)
  have hmb:hmid≤hbmax:=min_le_left _ _
  obtain ⟨aBig,LB,haBig,hLB,hBig⟩:=hBP hmid hm0 hmb
  let y₁:=min (hmid/2) (Real.log aBig/(4*π))
  have hy₁:0<y₁:=lt_min (half_pos hm0) (by positivity [Real.log_pos haBig])
  have h₁half:y₁≤hmid/2:=min_le_left _ _
  have h₁m:y₁<hmid:=(min_le_left _ _).trans_lt (half_lt_self hm0)
  have h₁A:heightRadius y₁<aBig:=by
    unfold heightRadius
    rw[←Real.exp_log (one_pos.trans haBig)]
    apply Real.exp_lt_exp.2
    have H:=mul_le_mul_of_nonneg_left (min_le_right (hmid/2) (Real.log aBig/(4*π))) Real.two_pi_pos.le
    rw[show 2*π*(Real.log aBig/(4*π))=Real.log aBig/2 by field_simp <;> ring] at H
    dsimp[y₁]
    linarith [Real.log_pos haBig]
  refine ⟨y₁,hy₁,?_⟩
  intro ya yO yI ye ha0 haO hi0 hie hO1 he1
  have hOm:yO<hmid:=hO1.trans_lt h₁m
  have hEm:ye<hmid:=he1.trans_lt h₁m
  have ham:ya<hmid:=haO.trans hOm
  have hOw:yO<w:=hOm.trans hmw
  have hIbig:heightRadius yI≤aBig:=(heightRadius_le (hie.le.trans he1)).trans h₁A.le
  have hIR:heightRadius yI≤R₀:=(heightRadius_le (((hie.le.trans he1).trans h₁m.le).trans hmw.le)).trans hwR.le
  have hOR:heightRadius yO≤R₀:=(heightRadius_le hOw.le).trans hwR.le
  obtain ⟨depthOuter,hdO,hDeepOuter⟩:=actual_uniform_prefix_collar_inclusion T M hc hδ hγ
    (heightRadius_pos (ha0.trans haO)) hR₀ hLs0 hLs
  obtain ⟨ts,hts,htsB,hThinS⟩:=actual_tower_uniform_funnel_thin T M hB hc hδ hLs0 hLs
    (heightRadius_pos (ha0.trans haO))
  obtain ⟨hsmax,hs0,hsθ,hSP⟩:=actual_tower_low_bridge T hB hc hθ hts (htsB.trans hBineq) hLs0 hLs (Cref:=Cref)
  let hlow:=min hsmax (ya/2)
  have hlo:0<hlow:=lt_min hs0 (half_pos ha0)
  have hla:hlow<ya:=(min_le_right _ _).trans_lt (half_lt_self ha0)
  obtain ⟨aSmall,LS,haSmall,hLS,hSmall⟩:=hSP hlow hlo (min_le_left _ _)
  obtain ⟨depthLow,hdL,hDeepLow⟩:=actual_uniform_suffix_collar_inclusion T M hc hδ hγ
    (heightRadius_pos (half_pos hlo)) hR₀ hLs0 hLs
  obtain ⟨depthSmall,hdS,hDeepSmall⟩:=actual_uniform_suffix_collar_inclusion T M hc hδ hγ
    haSmall hR₀ hLs0 hLs
  obtain ⟨LE,hLE,hEarly⟩:=strip_br (θ:=θ) (a₀:=hlow/2) (b₀:=yO) (a:=hlow) (b:=ya) (x₀:=0)
    (by positivity) (half_lt_self hlo) haO (hOw.trans hwθ).le hla.le
  obtain ⟨LT,hLT,hTransition⟩:=strip_br (θ:=θ) (a₀:=ya/2) (b₀:=w) (a:=ya) (b:=hmid) (x₀:=0)
    (by positivity) (half_lt_self ha0) hmw hwθ.le ham.le
  obtain ⟨LL,hLL,hLast⟩:=strip_br (θ:=θ) (a₀:=yI) (b₀:=w) (a:=ye) (b:=hmid) (x₀:=0)
    hi0.le hie hmw hwθ.le hEm.le
  obtain ⟨Lse,hLse,hShiftEarly⟩:=strip_br (θ:=θ) (a₀:=hlow/2) (b₀:=yO)
    (a:=ya) (b:=ya) (x₀:=Kshift) (by positivity) (by linarith) haO (hOw.trans hwθ).le le_rfl
  obtain ⟨Lsm,hLsm,hShiftMiddle⟩:=strip_br (θ:=θ) (a₀:=hmid/2) (b₀:=w)
    (a:=hmid) (b:=hmid) (x₀:=Kshift) (by positivity) (half_lt_self hm0) hmw hwθ.le le_rfl
  let lmin:=depthOuter+max depthLow depthSmall+2
  refine ⟨lmin,by omega,?_⟩
  intro l hl
  let h:=fun m:ℕ=>if m≤depthOuter then ya else if m<l then hmid else ye
  have hEl:∀m≤depthOuter,h m=ya:=fun m hm=>if_pos hm
  have hMid:∀m,depthOuter<m→m<l→h m=hmid:=fun m hm hml=>by simp[h,not_le.2 hm,hml]
  have hEnd:h l=ye:=by simp[h,show ¬ l≤depthOuter by omega]
  let Lbase:=LS+LB+2*LE+LT+LL
  let Lb:=Lbase+Lse+Lsm
  refine ⟨h,Lb,by dsimp[Lb,Lbase];positivity,?_,hEl 0 (Nat.zero_le _),hEnd,?_⟩
  · intro m
    dsimp[h]
    split_ifs <;> constructor <;> linarith [ham,hmw,hwθ,hEm]
  intro n a m hm W j hj O hPiece k hk
  have hΦd:DifferentiableOn ℂ W.Φ 𝔻:=
    ((W.A.Qdiff.comp W.D.φd W.D.φb.mapsTo).comp W.cover.diff (fun z hz=>(W.cover.maps hz).1))
  have hAt(k:ℕ)(hk:k≤l):∀v:Fin (T.p (n+l)),
      roundInside (T.K (n+l) v) (T.θ (n+l) v) (heightRadius yI)⊆
        roundInside (T.K (n+k) (T.residue n l v k)) (T.θ (n+k) (T.residue n l v k)) R₀:=
    fun v=>actual_descendant_collar_mono T M hc hk v hIR
  have hEarlyOuter(k:ℕ):roundInside (T.K (n+k) (T.residue n l a k)) (T.θ (n+k) (T.residue n l a k)) (heightRadius yO)⊆
      roundInside (T.K n (T.residue n l a 0)) (T.θ n (T.residue n l a 0)) (heightRadius yO):=
    actual_round_inside_mono (T.flower_geometry hc (n+k) (T.residue n l a k)).1
      (actual_residue_between T M n l a (Nat.zero_le k)) (T.exterior (n+k) (T.residue n l a k))
      (T.exterior n (T.residue n l a 0))
  have hLowDeep(k:ℕ)(hk:k+depthLow≤l):∀v:Fin (T.p (n+l)),
      roundInside (T.K (n+l) v) (T.θ (n+l) v) (heightRadius yI)⊆
        roundInside (T.K (n+k) (T.residue n l v k)) (T.θ (n+k) (T.residue n l v k)) (heightRadius (hlow/2)):=
    fun v=>(round_radius_mono hIR).trans (hDeepLow n l v k hk)
  have hSmallBridge(hm0:m≤depthOuter):
      Br W.Φ O LS (W.oldLift j ((hlow:ℂ)*I)) (W.childLift j ((hlow:ℂ)*I)):=by
    apply hSmall _ _ W j O _ hlow ⟨le_rfl,min_le_left _ _⟩ hlow ⟨le_rfl,min_le_left _ _⟩
    apply subset_trans _ hPiece
    apply actual_local_piece_in_deep_descendant_piece T M a hIR
      ((hThinS (n+m) _).trans (round_radius_mono hOR))
      ((hThinS (n+m) _).trans (hEarlyOuter m)) (hAt m hm.le)
    intro v
    exact (round_radius_mono hIR).trans (hDeepSmall n l v (m+1) (by dsimp[lmin] at hl;omega))
  have hBigBridge(hm0:depthOuter≤m):
      Br W.Φ O LB (W.oldLift j ((hmid:ℂ)*I)) (W.childLift j ((hmid:ℂ)*I)):=by
    apply hBig _ _ W j O _ hmid ⟨le_rfl,hmb⟩ hmid ⟨le_rfl,hmb⟩
    apply subset_trans _ hPiece
    exact actual_local_piece_in_deep_descendant_piece T M a hIR (hThinB (n+m) _)
      ((hThinB (n+m) _).trans (hDeepOuter n l a m hm0)) (hAt m hm.le)
      (fun v=>actual_descendant_collar_mono T M hc (m:=m+1) (by omega) v hIbig)
  have hOrdEarly(k:ℕ)(hk:k≤depthOuter+1){z:ℂ}(hz:hlow/2<z.im)(hz':z.im<yO):
      ordinaryPx (T.φ (n+k) (T.residue n l a k)) z∈O:=by
    apply hPiece
    exact actual_ordinary_band_in_descendant_piece T M a hOR (hEarlyOuter k) (hAt k (by dsimp[lmin] at hl;omega))
      (hLowDeep k (by dsimp[lmin] at hl;omega)) (by linarith) (heightRadius_lt hz).le (heightRadius_lt hz')
  have hOldEarly(hm0:m<depthOuter):
      Br W.Φ O LE (W.oldLift j ((ya:ℂ)*I)) (W.oldLift j ((hlow:ℂ)*I)):=by
    refine hEarly W.Φ (W.oldLift j) O hΦd (W.oldDiff j) (W.oldMaps j) ?_
      ((ya:ℂ)*I) ((hlow:ℂ)*I) ?_ ?_ ?_
    · intro z hz h0 h1
      change W.A.Q (W.D.φ (W.p (W.oldLift j z)))∈O
      rw[W.oldProject _ _ hz]
      exact hOrdEarly m (by omega) h0 h1
    all_goals simp [Icc,hla.le]
  have hChildEarly(hm0:m<depthOuter):
      Br W.Φ O LE (W.childLift j ((hlow:ℂ)*I)) (W.childLift j ((ya:ℂ)*I)):=by
    refine hEarly W.Φ (W.childLift j) O hΦd (W.childDiff j) (W.childMaps j) ?_
      ((hlow:ℂ)*I) ((ya:ℂ)*I) ?_ ?_ ?_
    · intro z hz h0 h1
      change W.A.Q (W.D.φ (W.p (W.childLift j z)))∈O
      rw[W.childProject _ _ hz,hj]
      exact hOrdEarly (m+1) (by omega) h0 h1
    all_goals simp [Icc,hla.le]
  have hOrdTrans(hm0:depthOuter=m){z:ℂ}(hz:ya/2<z.im)(hz':z.im<w):
      ordinaryPx (T.φ (n+m) (T.residue n l a m)) z∈O:=by
    apply hPiece
    refine actual_ordinary_band_in_descendant_piece T M a hwR.le
      ((round_radius_mono hwR.le).trans (hDeepOuter n l a m (by omega))) (hAt m hm.le) ?_
      (by linarith) (heightRadius_lt hz).le (heightRadius_lt hz')
    intro v
    exact (hLowDeep m (by dsimp[lmin] at hl;omega) v).trans
      (round_radius_mono (heightRadius_le (by linarith [hla])))
  have hTransBridge(hm0:depthOuter=m):
      Br W.Φ O LT (W.oldLift j ((ya:ℂ)*I)) (W.oldLift j ((hmid:ℂ)*I)):=by
    refine hTransition W.Φ (W.oldLift j) O hΦd (W.oldDiff j) (W.oldMaps j) ?_
      ((ya:ℂ)*I) ((hmid:ℂ)*I) ?_ ?_ ?_
    · intro z hz h0 h1
      change W.A.Q (W.D.φ (W.p (W.oldLift j z)))∈O
      rw[W.oldProject _ _ hz]
      exact hOrdTrans hm0 h0 h1
    all_goals simp [Icc,ham.le]
  have hOrdLast(hm0:m+1=l){z:ℂ}(hz:yI<z.im)(hz':z.im<w):
      ordinaryPx (T.φ (n+m+1) (T.residue n l a (m+1))) z∈O:=by
    apply hPiece
    refine actual_ordinary_band_in_descendant_piece T M a hwR.le
      ((round_radius_mono hwR.le).trans (hDeepOuter n l a (m+1) (by dsimp[lmin] at hl;omega)))
      (hAt (m+1) (by omega)) (fun v=>actual_descendant_collar_mono T M hc (by omega) v le_rfl)
      (by linarith) (heightRadius_lt hz).le (heightRadius_lt hz')
  have hLastBridge(hm0:m+1=l):
      Br W.Φ O LL (W.childLift j ((hmid:ℂ)*I)) (W.childLift j ((ye:ℂ)*I)):=by
    refine hLast W.Φ (W.childLift j) O hΦd (W.childDiff j) (W.childMaps j) ?_
      ((hmid:ℂ)*I) ((ye:ℂ)*I) ?_ ?_ ?_
    · intro z hz h0 h1
      change W.A.Q (W.D.φ (W.p (W.childLift j z)))∈O
      rw[W.childProject _ _ hz,hj]
      exact hOrdLast hm0 h0 h1
    all_goals simp [Icc,hEm.le]
  have hBase:Br W.Φ O Lbase (W.oldLift j ((h m:ℂ)*I)) (W.childLift j ((h (m+1):ℂ)*I)):=by
    rcases lt_trichotomy m depthOuter with ha|ha|ha
    · rw[hEl m ha.le,hEl (m+1) (by omega)]
      exact (((hOldEarly ha).trans (hSmallBridge ha.le)).trans (hChildEarly ha)).le (by dsimp[Lbase];linarith)
    · rw[hEl m ha.le,hMid (m+1) (by omega) (by dsimp[lmin] at hl;omega)]
      exact ((hTransBridge ha.symm).trans (hBigBridge ha.ge)).le (by dsimp[Lbase];linarith)
    · rw[hMid m ha hm]
      rcases (show m+1≤l by omega).lt_or_eq with H|H
      · rw[hMid (m+1) (by omega) H]
        exact (hBigBridge ha.le).le (by dsimp[Lbase];linarith)
      · rw[H,hEnd]
        exact ((hBigBridge ha.le).trans (hLastBridge H)).le (by dsimp[Lbase];linarith)

  have hShift:Br W.Φ O (Lse+Lsm) (W.oldLift j ((h m:ℂ)*I+k)) (W.oldLift j ((h m:ℂ)*I)):=by
    by_cases hEarly:m≤depthOuter
    · rw[hEl m hEarly]
      apply Br.le _ (show Lse≤Lse+Lsm by linarith)
      refine hShiftEarly W.Φ (W.oldLift j) O hΦd (W.oldDiff j) (W.oldMaps j) ?_
        ((ya:ℂ)*I+k) ((ya:ℂ)*I) ?_ ?_ ?_
      · intro z hz h0 h1
        change W.A.Q (W.D.φ (W.p (W.oldLift j z)))∈O
        rw[W.oldProject _ _ hz]
        exact hOrdEarly m (by omega) h0 h1
      · simp
      · simp
      · simpa using hk
    · have hAfter:depthOuter<m:=lt_of_not_ge hEarly
      rw[hMid m hAfter hm]
      apply Br.le _ (show Lsm≤Lse+Lsm by linarith)
      refine hShiftMiddle W.Φ (W.oldLift j) O hΦd (W.oldDiff j) (W.oldMaps j) ?_
        ((hmid:ℂ)*I+k) ((hmid:ℂ)*I) ?_ ?_ ?_
      · intro z hz h0 h1
        change W.A.Q (W.D.φ (W.p (W.oldLift j z)))∈O
        rw[W.oldProject _ _ hz]
        apply hPiece
        exact actual_ordinary_band_in_descendant_piece T M a hwR.le
          ((round_radius_mono hwR.le).trans (hDeepOuter n l a m hAfter.le)) (hAt m hm.le)
          (fun v=>actual_descendant_collar_mono T M hc hm.le v
            (heightRadius_le (by linarith [hie,he1,h₁half]))) (by linarith)
          (heightRadius_lt h0).le (heightRadius_lt h1)
      · simp
      · simp
      · simpa using hk
  exact (hShift.trans hBase).le (by dsimp[Lb];linarith)

end GeneralMultibrot.ActualPhaseAB10
