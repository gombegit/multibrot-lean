/- Complete literal finite-depth B10 piece chain for the prescribed
four heights. The output path is a concatenation of actual selected
normalized disk paths, with uniform class bound in the requested
physical target piece, not just a distance bound. -/
module
public import GeneralMultibrot.ActualB13PrescribedPieceShiftedStart
public import GeneralMultibrot.ActualB10PhysicalSidePaths
public import GeneralMultibrot.ActualPhaseAB10PrescribedPieces
public import GeneralMultibrot.ActualPhaseAB10FiniteMarkedClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB10BoundedPathClass GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 5000000
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_tower_prescribed_finite_piece_paths_shifted {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R₀ γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R₀ γ)(hB:0<B)
    (hc:c∈RepellingInfinite d)(hδ:0<δ)(hR₀:1<R₀)(hγ:0<γ)
    {θ Cref Ls Kshift:ℝ}(hθ:0<θ)(hKshift:0≤Kshift)(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls):
    ∃y₁:ℝ,0<y₁∧∀ya yO yI ye:ℝ,0<ya→ya<yO→0<yI→yI<ye→yO≤y₁→ye≤y₁→
      ∃lmin:ℕ,0<lmin∧∀l≥lmin,∃h:ℕ→ℝ,∃Lb:ℝ,0≤Lb∧
        (∀m,h m∈Ioo 0 θ)∧h 0=ya∧h l=ye∧
        ∀n (a:Fin (T.p (n+l))),
        ∀k:ℕ→ℤ,(∀m,|(k m:ℝ)|≤Kshift)→
        ∀W:∀m:ℕ,LocalStrips T (n+m) (T.residue n l a m) θ Cref,
        ∀O:Set ℂ,descendantPiece T n l a (heightRadius yO) (heightRadius yI)⊆O→
        ∃j:∀m:ℕ,Fin (T.q (n+m)),∃g:ℕ→ℝ→ℂ,
          (∀m,T.child (n+m) (T.residue n l a m) (j m)=T.residue n l a (m+1))∧
          (∀m<l,Pth 𝔻 ((W m).oldLift (j m) ((h m:ℂ)*I+k m))
            ((W m).childLift (j m) ((h (m+1):ℂ)*I)) (g m)∧Bp O Lb ((W m).Φ∘g m))∧
          let z:=fun m=>ordinaryPx (T.φ (n+m) (T.residue n l a m)) ((h m:ℂ)*I)
          let u:=fun m=>(W m).oldLift (j m) ((h m:ℂ)*I+k m)
          let v:=fun m=>(W m).childLift (j m) ((h (m+1):ℂ)*I)
          let Γ:=concatenate (z 0) (fun m=>(W m).Φ∘g m) l
          Pth O (ordinaryPx (T.φ n (T.residue n l a 0)) ((ya:ℂ)*I))
            (ordinaryPx (T.φ (n+l) a) ((ye:ℂ)*I)) Γ∧Bp O ((l:ℝ)*Lb) Γ∧
          SameClass (postcritical d c)ᶜ Γ
            (concatenate (z 0) (fun m=>(W m).Φ∘fun t:ℝ=>u m+(t:ℂ)*(v m-u m)) l):=by
  obtain ⟨y₁,hy₁,hP⟩:=actual_tower_prescribed_piece_bridges_shifted_start T M hB hc hδ hR₀ hγ hθ hKshift hLs0 hLs (Cref:=Cref)
  refine ⟨y₁,hy₁,?_⟩
  intro ya yO yI ye ha0 haO hi0 hie hO1 he1
  obtain ⟨lmin,hlmin,hL⟩:=hP ya yO yI ye ha0 haO hi0 hie hO1 he1
  refine ⟨lmin,hlmin,?_⟩
  intro l hl
  obtain ⟨h,Lb,hLb,hHeight,h0,hEnd,hStep⟩:=hL l hl
  have hl0:0<l:=hlmin.trans_le hl
  refine ⟨h,Lb,hLb,hHeight,h0,hEnd,?_⟩
  intro n a k hk W O hO
  choose j hj using fun m:ℕ=>T.residue_child n l a m
  let z:=fun m=>ordinaryPx (T.φ (n+m) (T.residue n l a m)) ((h m:ℂ)*I)
  let u:=fun m=>(W m).oldLift (j m) ((h m:ℂ)*I+k m)
  let v:=fun m=>(W m).childLift (j m) ((h (m+1):ℂ)*I)
  have hEx:∀m:ℕ,∃g:ℝ→ℂ,m<l→Pth 𝔻 (u m) (v m) g∧Bp O Lb ((W m).Φ∘g):=by
    intro m
    by_cases hm:m<l
    · obtain ⟨g,hG,hB⟩:=hStep n a m hm (W m) (j m) (hj m) O hO (k m) (hk m)
      exact ⟨g,fun _=>⟨hG,hB⟩⟩
    · exact ⟨fun _=>0,fun h=>False.elim (hm h)⟩
  choose g hg using hEx
  have hS(m:ℕ):((h m:ℂ)*I)∈S θ:=by
    change 0<((h m:ℂ)*I).im∧((h m:ℂ)*I).im<θ
    simpa using hHeight m
  have hSt(m:ℕ)(hm:m<l):(W m).Φ (g m 0)=z m:=by
    rw[(hg m hm).1.2.2.1]
    have hZ:((h m:ℂ)*I+(k m:ℂ))∈S θ:=by
      simpa[S,add_im] using hS m
    exact ((W m).oldProject (j m) _ hZ).trans (ordinaryPx_add_int _ _ _)
  have hEn(m:ℕ)(hm:m<l):(W m).Φ (g m 1)=z (m+1):=by
    rw[(hg m hm).1.2.2.2]
    have H:=(W m).childProject (j m) _ (hS (m+1))
    rwa[hj m] at H
  have hPath:∀m<l,Pth O (z m) (z (m+1)) ((W m).Φ∘g m)∧Bp O Lb ((W m).Φ∘g m):=
    fun m hm=>⟨⟨(hg m hm).2.1,(hg m hm).2.2.1,hSt m hm,hEn m hm⟩,(hg m hm).2⟩
  have hStart:z 0∈O:=hSt 0 hl0 ▸ (hg 0 hl0).2.2.1 zero_mem
  obtain ⟨hΓ,hBp⟩:=concatenate_bounded hStart hPath l le_rfl
  have hz0:z 0=ordinaryPx (T.φ n (T.residue n l a 0)) ((ya:ℂ)*I):=by simp[z,h0]
  have hzL:z l=ordinaryPx (T.φ (n+l) a) ((ye:ℂ)*I):=by simp[z,hEnd,T.residue_last n l a]
  have hProjD(m:ℕ):DifferentiableOn ℂ (W m).Φ 𝔻:=
    ((W m).A.Qdiff.comp (W m).D.φd (W m).D.φb.mapsTo).comp (W m).cover.diff
      (fun z hz=>((W m).cover.maps hz).1)
  have hAvoid(m:ℕ):MapsTo (W m).Φ 𝔻 (postcritical d c)ᶜ:=(W m).Φ_avoid_postcritical M hc
  have hBase:z 0∈(postcritical d c)ᶜ:=hSt 0 hl0 ▸ hAvoid 0 ((hg 0 hl0).1.2.1 zero_mem)
  have hClass:∀m≤l,SameClass (postcritical d c)ᶜ
      (concatenate (z 0) (fun k=>(W k).Φ∘g k) m)
      (concatenate (z 0) (fun k=>(W k).Φ∘fun t:ℝ=>u k+(t:ℂ)*(v k-u k)) m):=by
    intro m
    induction m with
    | zero=>intro _;exact SameClass.refl continuousOn_const (fun _ _=>hBase)
    | succ m ih=>
      intro hm
      have H:=actual_disk_segment_same_class (hProjD m).continuousOn (hAvoid m) (hg m (by omega)).1
      have hEqual:concatenate (z 0) (fun k=>(W k).Φ∘g k) m 1=(W m).Φ (g m 0):=
        ((concatenate_bounded hStart hPath m (by omega)).1.2.2.2).trans (hSt m (by omega)).symm
      exact (ih (by omega)).cat H hEqual
  refine ⟨j,g,hj,hg,?_⟩
  change Pth O _ _ (concatenate (z 0) (fun m=>(W m).Φ∘g m) l)∧_∧_
  rw[←hz0,←hzL]
  exact ⟨hΓ,hBp,hClass l le_rfl⟩

end GeneralMultibrot.ActualPhaseAB10
