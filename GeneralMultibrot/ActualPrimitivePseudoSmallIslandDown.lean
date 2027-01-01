/- The actual corrected fine island has one physical downstairs
complete inverse disk, calibrated to the exact same global and local
monodromy labels. This is the true down_isl field before enlargement. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open scoped Classical
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy GeneralMultibrot.ActualPrimitivePseudoMonodromyDiskModel
open GeneralMultibrot.ActualPrimitivePseudoGaloisFrame GeneralMultibrot.ActualPrimitivePseudoFrameDeck
open GeneralMultibrot.ActualMonodromyQA GeneralMultibrot.PrimitiveActualGaloisAction
open GeneralMultibrot.PrimitiveActualGaloisFactor GeneralMultibrot.PrimitiveActualGaloisIslands
open GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels
namespace GeneralMultibrot.ActualPrimitivePseudoSmallIslandDown
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2200000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}(O:Outer M)(hd:2≤d)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) O
local notation "π₀"=>π (τ:=τ) O
local notation "baseX"=>commonPoint (τ:=τ) O
local notation "hp₀"=>covered (τ:=τ) O hd
local notation "G₀"=>globalGroup (τ:=τ) O hd
local notation "H₀"=>localGroup (τ:=τ) O hd
variable {m:ℕ}(u:Fin (m+1)≃↥(Sheet (τ:=τ) O))
local notation "S₀"=>↥(Regular (P:=π₀) (x₀:=baseX) (m:=m) u)
local notation "g₀"=>projection (P:=π₀) (x₀:=baseX) (m:=m) u
local notation "f₀"=>factor (P:=π₀) (x₀:=baseX) (m:=m) u
variable [lpc:LocallyPathConnectedSpace ↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O)]

def down (I:Isl O u):M.level (τ*p):=
  let i:=(actual_fine_isl_surj O hd u I).choose
  let g:=(actual_fine_isl_surj O hd u I).choose_spec.choose
  dk O hd i (g.val (u 0))

theorem actual_fine_down_isl (i:ZMod p)(g:G₀):
    down O hd u (isl O hd u i g)=dk O hd i (g.val (u 0)):=by
  let I:=isl O hd u i g
  let j:=(actual_fine_isl_surj O hd u I).choose
  let e:=(actual_fine_isl_surj O hd u I).choose_spec.choose
  have he:isl O hd u j e=I:=(actual_fine_isl_surj O hd u I).choose_spec.choose_spec
  have hj:j=i:=congrArg Sigma.fst he
  change dk O hd j (e.val (u 0))=dk O hd i (g.val (u 0))
  have hE:isl O hd u i e=isl O hd u i g:=by simpa only[hj] using he
  obtain ⟨η,hη,hEq⟩:=(actual_fine_isl_eq O hd u i e g).1 hE
  rw[hj]
  apply (dk_eq O hd i _ _).2
  exact ⟨⟨η,hη⟩,congrFun (congrArg Equiv.toFun hEq) (u 0) |>.symm⟩

/-- Every point of the actual fine upper island projects into this
one full physical downstairs inverse component. -/
theorem actual_fine_down_membership (I:Isl O u)(z:S₀)(hz:z∈I.2.val):
    (f₀ z:ℂ)∈(down O hd u I).val:=by
  obtain ⟨i,g,hI⟩:=actual_fine_isl_surj O hd u I
  rw[←hI] at hz ⊢
  rw[actual_fine_down_isl]
  let x:=marked O hd u i g
  have hx:x∈region O u i:=marked_mem O hd u i g
  have hMem:z∈connectedComponentIn (region O u i) x:=hz
  let Q:S₀→ℂ:=fun w=>(f₀ w:ℂ)
  have hQ:Continuous Q:=continuous_subtype_val.comp (factor_cont u)
  have hMap:MapsTo Q (region O u i) (M.pre (τ*p) i):=by
    intro w hw
    exact hw
  have hC:Q z∈connectedComponentIn (M.pre (τ*p) i) (Q x):=
    (hQ.continuousOn.mapsTo_connectedComponentIn hx hMem) |> connectedComponentIn_mono (Q x) (mapsTo_iff_image_subset.1 hMap)
  have hCoord:=congrArg Subtype.val (coordinate_localFrame (P:=π₀) (x₀:=baseX) (m:=m) hp₀ u
    (localPoint (τ:=τ) O i) (localPath (τ:=τ) O i) g 0)
  have hEq:Q x=pos O hd i (g.val (u 0)):=congrArg Subtype.val hCoord
  rw[hEq] at hC
  exact hC
end GeneralMultibrot.ActualPrimitivePseudoSmallIslandDown
