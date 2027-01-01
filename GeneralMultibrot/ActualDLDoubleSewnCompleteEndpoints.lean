/-
Completed selected second-sewn prefixes in the actual earlier
original cap. The projection has the SAME terminal point as
the first lagged lift v at its essential-gap time. When the
terminal physical point belongs to the earlier compact cap B,
its earlier sewn coordinate is exactly the cap homeomorphism,
not an arbitrary sheet over the same physical point.
Source recovery, revalidation pending.
-/
module
public import GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval MeasureTheory
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualDLDoubleSewnEmbedding GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
namespace GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
set_option autoImplicit false
set_option maxHeartbeats 3000000
local notation "Ipar"=>Ioo (0:ℝ) 1

variable {κ:Type*}{p:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}{i:Fin p}
variable {r:ℝ}{q:ℂ→ℂ}{Y' K' B₀:Set ℂ}
variable {R:FilledEnd (V\⋃j,K j) (K i)}{T:FilledEnd Y' K'}{I₀:NestedInclusion R T}
variable {C:FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B)}
variable {A:PrefixSeed (r:=r) (q:=q) (B₀:=B₀) R T I₀ C}
variable (P:κ→SelectedLaggedPrefix R T I₀ C A)
variable (F:∀j,LiteralSecondPrefix (P j))
variable (A₀:FilledEnd (V\L) B)(E:DoubleEmbedding i R C A₀)

/-- Exact terminal cap coordinate whenever that literal contact
belongs to the earlier compact mark. No global injectivity of
A₀.Q, R.Q, C.Q, or nested inclusion is used. -/
theorem actual_second_prefix_terminal_cap (hB:B⊆K i∩L)
    (j:κ)(hFull:Full P F j){y:ℂ}(hy:y∈B)(hY:(P j).v (P j).s=R.H y):
    E.G ((F j).L.g 1)=A₀.H y:=by
  have hT:=actual_complete_prefix_terminal P F j hFull
  rw [hY] at hT
  have hzC:(F j).L.g 1∈C.C:=by
    by_contra hn
    have hOut:=C.exterior ⟨hFull.2.1,hn⟩
    rw [hT] at hOut
    exact hOut.2 (mem_image_of_mem _ (hB hy))
  have hyA:A₀.H y∈A₀.C:=A₀.HC ▸ mem_image_of_mem _ hy
  apply A₀.Qcap.injOn (E.Gcap hzC) hyA
  rw [E.proj _ hFull.2.1,hT,show R.Q (R.H y)=y from R.QH (R.KV (hB hy).1),
    show A₀.Q (A₀.H y)=y from A₀.QH (A₀.KV hy)]

/-- Project the genuinely completed earlier prefix through its
univalent double-sewn embedding. Both endpoints are in the
original earlier domain; the smooth path in that domain
retains its literal full source projection and simple interior. -/
theorem actual_second_completed_original_prefix
    (qi:InjOn q (Bx r))(j:κ)(hPB:(P j).p∈B)(hFull:Full P F j):
    ∃W:PhysicalPrefix A₀.D
      (smoothCurve (E.G∘(F j).L.g) (E.Gd.continuousOn.comp (F j).L.gd.continuousOn (F j).L.gm)),
      W.g 0=A₀.H ((P j).p)∧W.g 1=E.G ((F j).L.g 1)∧
      (∀t∈Ipar,W.g t=E.G ((F j).L.g t))∧
      A₀.Q (W.g 1)=R.Q ((P j).v (P j).s):=by
  let L₀:=(F j).L
  obtain ⟨W,hW0,hW1,hRel⟩:=L₀.complete_physical_prefix qi hFull
  let α:Path (W.g 0) (W.g 1):=⟨⟨fun t=>W.g t,W.continuous.comp continuous_subtype_val⟩,rfl,rfl⟩
  have hWc:∀t:I,W.g t∈C.D:=by
    intro t
    rcases eq_or_lt_of_le t.2.1 with h|h
    · rw [←h,hW0]
      exact C.CD (C.HC ▸ mem_image_of_mem _ (mem_image_of_mem _ hPB))
    rcases eq_or_lt_of_le t.2.2 with h'|h'
    · rw [h',hW1]
      exact hFull.2.1
    exact W.maps ⟨h,h'⟩
  let β:Path (E.G (W.g 0)) (E.G (W.g 1)):=
    ⟨⟨fun t=>E.G (W.g t),E.Gd.continuousOn.comp_continuous
      (W.continuous.comp continuous_subtype_val) hWc⟩,rfl,rfl⟩
  have hB:EqOn β.extend (E.G∘W.g) Ipar:=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    rfl
  have hEq:EqOn W.g L₀.g Ipar:=by
    intro t ht
    have he:=congrArg (fun γ:Curve Ipar ℂ=>γ.path ⟨t,ht⟩) W.curve
    exact he.symm
  have βd:DifferentiableOn ℝ β.extend Ipar:=
    ((E.Gd.restrictScalars ℝ).comp W.diff W.maps).congr hB
  have βm:MapsTo β.extend Ipar A₀.D:=fun t ht=>(hB ht).symm ▸ E.Gm (W.maps ht)
  have βi:InjOn β.extend Ipar:=by
    intro a ha b hb he
    apply W.simple ha hb
    apply E.Gi (W.maps ha) (W.maps hb)
    exact (hB ha).symm.trans (he.trans (hB hb))
  have hG:EqOn β.extend (E.G∘ L₀.g) Ipar:=by
    intro t ht
    exact (hB ht).trans (congrArg E.G (hEq ht))
  let W':PhysicalPrefix A₀.D
      (smoothCurve (E.G∘ L₀.g) (E.Gd.continuousOn.comp L₀.gd.continuousOn L₀.gm)):=
    ⟨β.extend,β.continuous_extend,βd,βm,βi,(smoothCurve_eqOn hG).symm⟩
  refine ⟨W',?_ ,?_,hG,?_⟩
  · change β.extend 0=A₀.H ((P j).p)
    rw [Path.extend_zero,hW0,E.cap _ hPB]
  · change β.extend 1=E.G ((F j).L.g 1)
    rw [Path.extend_one,hW1]
  · change A₀.Q (β.extend 1)=R.Q ((P j).v (P j).s)
    rw [Path.extend_one,hW1,E.proj _ hFull.2.1,actual_complete_prefix_terminal P F j hFull]


/-- Recover the precise original selected label and completion from
any smooth representation of its image in the earlier cap. -/
theorem actual_second_completed_original_family
    (qi:InjOn q (Bx r))(hPB:∀j,(P j).p∈B)
    {γ:Curve Ipar ℂ}(hγ:γ∈smoothProjectedFamily E.Gd (fullSource P F)):
    ∃j:κ,Full P F j∧∃W:PhysicalPrefix A₀.D γ,
      W.g 0=A₀.H ((P j).p)∧W.g 1=E.G ((F j).L.g 1)∧
      (∀t∈Ipar,W.g t=E.G ((F j).L.g t))∧
      A₀.Q (W.g 1)=R.Q ((P j).v (P j).s):=by
  obtain ⟨g,gd,gm,⟨j,hFull,hEq⟩,rfl⟩:=hγ
  have he:EqOn (E.G∘g) (E.G∘(F j).L.g) Ipar:=by
    intro t ht
    have h:=congrArg (fun δ:Curve Ipar ℂ=>δ.path ⟨t,ht⟩) hEq
    exact congrArg E.G h
  rw [smoothCurve_eqOn (hf:=E.Gd.continuousOn.comp (F j).L.gd.continuousOn (F j).L.gm) he]
  obtain ⟨W,hW⟩:=actual_second_completed_original_prefix P F A₀ E qi j (hPB j) hFull
  exact ⟨j,hFull,W,hW⟩

end GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
