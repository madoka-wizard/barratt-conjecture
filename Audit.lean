import Barratt

/-! Query both the full types and their kernel dependencies.
The geometric parameters in the types are not extra Lean axioms. -/
open Barratt

#print Barratt.WitnessGoal
#print Barratt.Conjecture
#check Barratt.CubeMap.extension_iff
#check Barratt.Sphere.Construction.comparison
#check Barratt.Sphere.Construction.pinched_null
#check Barratt.odd_in_kernel
#check Barratt.Comparison.even_on_kernel_eight
#check Barratt.exists_witness_of_geometry
#check Barratt.HopfCell.homeo
#check Barratt.Delta.anti
#check Barratt.Phi.fixed_outer
#check Barratt.Phi.fixed_inner
#check Barratt.Phi.extension
#check Barratt.Actual.four
#check Barratt.Actual.projected
#check Barratt.AS.cell_class
#check Barratt.AS.projected_nonzero
#check Barratt.AS.bacc_top
#check Barratt.AS.normalization
#check Barratt.Actual.row_odd
#check Barratt.Actual.witness_of_row
#check Barratt.Samelson.four
#check Barratt.GroupModel.projected
#check Barratt.exists_witness_of_model
#check Barratt.Relative.cut_formula
#check Barratt.Relative.read_coefficient
#check Barratt.exists_witness_of_cell
#check Barratt.UpperSphere.homeo
#check Barratt.UpperSphere.high_homotopic
#check Barratt.UpperSphere.section_induced
#check Barratt.CellMap.homeo
#check Barratt.CellMap.projected
#check Barratt.exists_witness_of_normalization
#check Barratt.refutation_of_normalization
#check Barratt.identity_order_of_geometry
#check Barratt.refutation_of_witness
#check Barratt.refutation_of_geometry
#check Barratt.four_cell_of_geometry

#print axioms Barratt.HopfCone.lower_embedding
#print axioms Barratt.HopfCone.cone_zero
#print axioms Barratt.HopfCone.cone_one
#print axioms Barratt.HopfCone.cone_base
#print axioms Barratt.Characteristic.cone_top
#print axioms Barratt.HopfCell.homeo
#print axioms Barratt.HopfCell.homeo_top
#print axioms Barratt.Frames.fourHomeo
#print axioms Barratt.Frames.sevenHomeo
#print axioms Barratt.Swap.deform_finish
#print axioms Barratt.Equator.embed_combine
#print axioms Barratt.Delta.anti
#print axioms Barratt.Turn.swap_class
#print axioms Barratt.Permute.sign_rule
#print axioms Barratt.Double.inner
#print axioms Barratt.Slot.mixed_zero
#print axioms Barratt.Block.signed
#print axioms Barratt.Phi.fixed_outer
#print axioms Barratt.Phi.fixed_inner
#print axioms Barratt.Phi.four
#print axioms Barratt.Phi.extension
#print axioms Barratt.Phi.extension_face
#print axioms Barratt.Overlap.commute_prod
#print axioms Barratt.Cohen.Relations.jacobi
#print axioms Barratt.CohenMaps.identities
#print axioms Barratt.Balanced.lift_homotopy
#print axioms Barratt.Samelson.antiL
#print axioms Barratt.Samelson.jacobi
#print axioms Barratt.Samelson.antiM
#print axioms Barratt.Samelson.four
#print axioms Barratt.GroupModel.in_kernel
#print axioms Barratt.GroupModel.construction
#print axioms Barratt.GroupModel.lift
#print axioms Barratt.GroupModel.bottom_four
#print axioms Barratt.GroupModel.projected
#print axioms Barratt.exists_witness_of_model
#print axioms Barratt.ExchangeAxis.inv
#print axioms Barratt.Relative.comparison
#print axioms Barratt.Relative.independent
#print axioms Barratt.Cofiber.factor_proj
#print axioms Barratt.Relative.cut_formula
#print axioms Barratt.James.relative_ccab
#print axioms Barratt.Relative.read_coefficient
#print axioms Barratt.Relative.odd_in_kernel
#print axioms Barratt.exists_witness_of_cell
#print axioms Barratt.DeltaCell.projected
#print axioms Barratt.UpperSlot.q_mixed
#print axioms Barratt.ReadCell.projected
#print axioms Barratt.Chart.homeo
#print axioms Barratt.Chart.one_good
#print axioms Barratt.Chart.susp_good
#print axioms Barratt.CellMap.good
#print axioms Barratt.UpperSphere.homeo
#print axioms Barratt.UpperSphere.high_homotopic
#print axioms Barratt.UpperSphere.section_rel
#print axioms Barratt.UpperSphere.high_surjective
#print axioms Barratt.CellMap.homeo
#print axioms Barratt.CellMap.representative
#print axioms Barratt.CellMap.projected
#print axioms Barratt.CellMap.degree_top
#print axioms Barratt.exists_witness_of_normalization
#print axioms Barratt.refutation_of_normalization
#print axioms Barratt.Z_pathConnected
#print axioms Barratt.X_compact
#print axioms Barratt.X_t2
#print axioms Barratt.CubeMap.extension_iff
#print axioms Barratt.Sphere.Bracket.fill
#print axioms Barratt.Sphere.Construction.comparison
#print axioms Barratt.Sphere.Construction.pinched_null
#print axioms Barratt.adjointEquiv
#print axioms Barratt.pinch_fiber
#print axioms Barratt.Reduced.hopf
#print axioms Barratt.pinch_pairs
#print axioms Barratt.Reduced.project_eq
#print axioms Barratt.James.coefficient
#print axioms Barratt.James.one_hit
#print axioms Barratt.Edge.edge_cycle
#print axioms Barratt.Gap.filtration
#print axioms Barratt.Transfer.lift
#print axioms Barratt.Survival.survives
#print axioms Barratt.Square.classify
#print axioms Barratt.Target.boundary_isCycle
#print axioms Barratt.Target.detected_cycle
#print axioms Barratt.Differential.d₂_xi
#print axioms Barratt.Stable.no_pair
#print axioms Barratt.odd_in_kernel
#print axioms Barratt.Comparison.even_on_kernel_eight
#print axioms Barratt.exists_witness_of_geometry
#print axioms Barratt.Reduced.upper
#print axioms Barratt.identity_order_of_geometry
#print axioms Barratt.identityOrder_iff
#print axioms Barratt.refutation_of_witness
#print axioms Barratt.refutation_of_geometry
#print axioms Barratt.four_cell_of_geometry
#print axioms Barratt.Collar.respects_inc
#print axioms Barratt.LoopFam.homotopic_of_cls
#print axioms Barratt.LoopFam.commute_separated
#print axioms Barratt.Face.norm_rel
#print axioms Barratt.FourFaces.rel
#print axioms Barratt.LoopEval.equal
#print axioms Barratt.LoopFam.relations
#print axioms Barratt.LoopSamelson.skewL
#print axioms Barratt.LoopSamelson.jacobi
#print axioms Barratt.LoopSamelson.skewM
#print axioms Barratt.Actual.four
#print axioms Barratt.Actual.agree
#print axioms Barratt.Actual.construction
#print axioms Barratt.Actual.x
#print axioms Barratt.Actual.contraction
#print axioms Barratt.Actual.in_kernel
#print axioms Barratt.Actual.projected
#print axioms Barratt.Actual.detected
#print axioms Barratt.Actual.eight_ne_one
#print axioms Barratt.AS.d_d
#print axioms Barratt.AS.prism_formula
#print axioms Barratt.AS.d_cup
#print axioms Barratt.AS.homotopy_sub
#print axioms Barratt.AS.Collapse.descend_closed
#print axioms Barratt.AS.Trace.reflects
#print axioms Barratt.AS.Strong.times
#print axioms Barratt.AS.Red.sus_strong
#print axioms Barratt.AS.Red.smash_strong
#print axioms Barratt.AS.sphere_class
#print axioms Barratt.AS.susp_vanish
#print axioms Barratt.AS.seven_vanish
#print axioms Barratt.AS.projective_class
#print axioms Barratt.AS.upper_class
#print axioms Barratt.AS.cell_class
#print axioms Barratt.AS.visible_induced
#print axioms Barratt.AS.fundamental_visible
#print axioms Barratt.AS.projected_nonzero
#print axioms Barratt.AS.top_nonzero
#print axioms Barratt.AS.degree_chart
#print axioms Barratt.AS.bacc_top
#print axioms Barratt.AS.normalization
#print axioms Barratt.Actual.row_odd
#print axioms Barratt.Actual.witness_of_row
#print axioms Barratt.AS.power_exact
#print axioms Barratt.AS.moore_extend
#print axioms Barratt.AS.moore_class
#print axioms Barratt.AS.Red.susp_restrict
#print axioms Barratt.AS.Red.smash_restrict
#print axioms Barratt.AS.Letters.mod2
#print axioms Barratt.AS.Letters.mod4
#print axioms Barratt.AS.Letters.incA
#print axioms Barratt.AS.Letters.incC
#print axioms Barratt.AS.Letters.fundamental
#check Barratt.Hit.detect_formula
#check Barratt.Hit.detected
#check Barratt.Actual.x_ne_one
#print axioms Barratt.Bands.disjoint
#print axioms Barratt.Hit.test
#print axioms Barratt.Hit.test_inside
#print axioms Barratt.Hit.erase_path
#print axioms Barratt.Hit.normalize_motion
#print axioms Barratt.Hit.all_blocks
#print axioms Barratt.Hit.FiniteWord.computation
#print axioms Barratt.Hit.block_value
#print axioms Barratt.Hit.word_formula
#print axioms Barratt.Hit.canonical_rel
#print axioms Barratt.Hit.shift_apply
#print axioms Barratt.Hit.scan_onTop
#print axioms Barratt.AS.ambient_restrict
#print axioms Barratt.AS.ambient_strong
#print axioms Barratt.AS.strong_susp
#print axioms Barratt.Hit.detect_formula
#print axioms Barratt.Hit.signal
#print axioms Barratt.Hit.detected
#print axioms Barratt.Hit.relative_nonzero
#print axioms Barratt.Hit.sphere_nonzero
#print axioms Barratt.Actual.x_ne_one
#print axioms Barratt.Actual.in_kernel_nontrivial
#check Barratt.Hit.divides
#check Barratt.Actual.four_dvd
#check Barratt.Actual.lower_bound_four
#print axioms Barratt.AS.Strong.order
#print axioms Barratt.AS.reading_mul
#print axioms Barratt.AS.reading_pow
#print axioms Barratt.AS.order_divisible
#print axioms Barratt.Hit.detect_divides
#print axioms Barratt.Hit.relative_divides
#print axioms Barratt.Hit.divides
#print axioms Barratt.Actual.four_dvd
#print axioms Barratt.Actual.two_ne_one
#print axioms Barratt.Actual.lower_bound_four
#check Barratt.AS.Oriented.on_sensor
#check Barratt.AS.Window.force
#check Barratt.Hit.Extension.four
#check Barratt.Hit.Extension.eight
#check Barratt.Hit.Extension.signed_shuffle
#check Barratt.Hit.Extension.edge_nonzero
#check Barratt.Hit.Extension.eight_ne_of_edge_pair
#print axioms Barratt.AS.Moore.integral_lower
#print axioms Barratt.AS.exact_divide_four
#print axioms Barratt.AS.Bock.lift
#print axioms Barratt.AS.Bock.force
#print axioms Barratt.AS.cube_vanish
#print axioms Barratt.AS.Cone.over_vanish
#print axioms Barratt.AS.Oriented.mod2
#print axioms Barratt.AS.Oriented.mod4
#print axioms Barratt.AS.Oriented.on_sensor
#print axioms Barratt.AS.Bock.smash
#print axioms Barratt.AS.Frame.read_perm
#print axioms Barratt.AS.Frame.read_relabel
#print axioms Barratt.AS.commute_cup
#print axioms Barratt.CubeMap.Slide.press_end
#print axioms Barratt.Hit.extend
#print axioms Barratt.Hit.shuffle
#print axioms Barratt.Hit.Extension.low_reading
#print axioms Barratt.Hit.Extension.four
#print axioms Barratt.Hit.Extension.eight
#print axioms Barratt.Hit.Extension.signed_shuffle
#print axioms Barratt.Hit.Extension.defect_value
#print axioms Barratt.Hit.Extension.edge_nonzero
#print axioms Barratt.Hit.Extension.four_ne_of_edge
#print axioms Barratt.Hit.Extension.pair_odd
#print axioms Barratt.Hit.Extension.eight_ne_of_edge_pair
#print axioms Barratt.AS.d_higher
#print axioms Barratt.AS.higher_top
#print axioms Barratt.AS.Red.square_pull_exact
#print axioms Barratt.AS.Red.square_congr
#print axioms Barratt.AS.Red.square_add
#check Barratt.AS.Red.cartan
#check Barratt.AS.plane_square
#check Barratt.Actual.four_ne_one
#check Barratt.Actual.lower_bound_eight
#print axioms Barratt.AS.Red.sq_sus
#print axioms Barratt.AS.Bin.Valid.diagonal
#print axioms Barratt.AS.cartan
#print axioms Barratt.AS.Red.cartan
#print axioms Barratt.AS.Bock.low
#print axioms Barratt.Plane.identify
#print axioms Barratt.AS.intersection_formula
#print axioms Barratt.AS.plane_vanish
#print axioms Barratt.AS.plane_square
#print axioms Barratt.AS.upperProduct_strong
#print axioms Barratt.AS.Letters.edge_square
#print axioms Barratt.AS.Oriented.squares
#print axioms Barratt.Hit.Extension.edge_exact
#print axioms Barratt.Actual.four_ne_one
#print axioms Barratt.Actual.lower_bound_eight
#check Barratt.AS.lift_sq_four
#check Barratt.AS.Orbit.edge_mod_four
#check Barratt.Hit.Extension.geometric_edge
#check Barratt.Hit.Extension.odd
#check Barratt.Hit.Extension.eight_ne_of_pair
#print axioms Barratt.AS.Quad.symmetric_relation
#print axioms Barratt.AS.sq_one_four_zero
#print axioms Barratt.AS.sq_one_bock
#print axioms Barratt.AS.divide_two
#print axioms Barratt.AS.local_primitive
#print axioms Barratt.AS.Pair.descend
#print axioms Barratt.AS.Pair.inject
#print axioms Barratt.AS.Pair.count
#print axioms Barratt.AS.Cells.sizes
#print axioms Barratt.AS.carries_outer
#print axioms Barratt.AS.Orbit.size
#print axioms Barratt.AS.Orbit.read_left
#print axioms Barratt.AS.Orbit.Data.sq_sum
#print axioms Barratt.AS.Orbit.Good.basis
#print axioms Barratt.AS.Orbit.Good.total_zero
#print axioms Barratt.AS.joint_lift
#print axioms Barratt.AS.lift_sq_four
#print axioms Barratt.AS.Orbit.edge_mod_four
#print axioms Barratt.Hit.Extension.geometric_edge
#print axioms Barratt.Hit.Extension.odd
#print axioms Barratt.Hit.Extension.eight_ne_of_pair
#check Barratt.Pairing.nonzero_cup
#check Barratt.Pairing.hopf_nonzero
#print axioms Barratt.AS.Hopf.compare
#print axioms Barratt.Pairing.gap
#print axioms Barratt.Pairing.read_pair
#print axioms Barratt.AS.Cone.reduced_vanish
#print axioms Barratt.Pairing.nonzero_cup
#print axioms Barratt.Pairing.hopf_nonzero
#check Barratt.Pairing.forced_square
#print axioms Barratt.Pairing.projected
#print axioms Barratt.Pairing.exclude_square
#print axioms Barratt.Pairing.forced_square
#check Barratt.Sym.Table.expand
#check Barratt.Sym.Table.independent
#check Barratt.Sym.Table.mixed_lower
#print axioms Barratt.Sym.FiniteType.table
#print axioms Barratt.Sym.trace_square
#print axioms Barratt.Sym.path_acyclic
#print axioms Barratt.Sym.Table.expand
#print axioms Barratt.Sym.Table.independent
#print axioms Barratt.Sym.Table.mixed_lower
#check Barratt.Sym.em_basis
#check Barratt.Sym.Trans.propagate
#check Barratt.Sym.Seq.global_bound
#print axioms Barratt.Sym.hirsch
#print axioms Barratt.Sym.DG.Transfer.more
#print axioms Barratt.Sym.corr_diff
#print axioms Barratt.Sym.to_vertex
#print axioms Barratt.Sym.em_basis
#print axioms Barratt.Sym.Trans.propagate
#print axioms Barratt.Sym.Seq.global_bound
#check Barratt.Sym.Adem.ordinary
#check Barratt.Sym.Index.independent
#check Barratt.Sym.Index.induct_atoms
#print axioms Barratt.Sym.Adem.symmetric_relation
#print axioms Barratt.Sym.primary_induction
#print axioms Barratt.Sym.down_atom
#print axioms Barratt.Sym.em_starts
#print axioms Barratt.Sym.Adem.ordinary
#print axioms Barratt.Sym.Index.independent
#print axioms Barratt.Sym.Index.induct_atoms
#check Barratt.Steen.Cert.ranges
#check Barratt.Steen.Cert.exact0
#check Barratt.Steen.Cert.exact1
#check Barratt.Steen.Cert.exact2
#print axioms Barratt.Steen.Cert.correct
#print axioms Barratt.Steen.Action.columns
#print axioms Barratt.Steen.Space.code_inj
#print axioms Barratt.Steen.Space.code_surj
#print axioms Barratt.Steen.Pivots.lower
#print axioms Barratt.Steen.Free.exact_at
#print axioms Barratt.Steen.Cert.ranges
#print axioms Barratt.Steen.Cert.exact0
#print axioms Barratt.Steen.Cert.exact1
#print axioms Barratt.Steen.Cert.exact2
#check Barratt.Steen.Action.resolution
#check Barratt.Steen.Cert.sphere
#print axioms Barratt.Steen.Resolved.horse
#print axioms Barratt.Steen.one_cell
#print axioms Barratt.Steen.Resolved.shifted
#print axioms Barratt.Steen.Map.projective
#print axioms Barratt.Steen.Action.resolution
#print axioms Barratt.Steen.Cert.sphere
#check Barratt.Sym.Cof.low_realize
#check Barratt.Sym.Cof.low_exact
#check Barratt.Sym.factor
#check Barratt.Sym.Cech.decompose
#print axioms Barratt.Sym.epsilon_nat
#print axioms Barratt.Sym.des_surj
#print axioms Barratt.Sym.des_exact
#print axioms Barratt.Sym.Cof.low_square
#print axioms Barratt.Sym.P.acyclic
#print axioms Barratt.Sym.Cech.below
#print axioms Barratt.Sym.Cech.inject
#print axioms Barratt.Sym.Cech.flow_surj
#print axioms Barratt.Sym.Cech.starts
#print axioms Barratt.Sym.Law.cop_flow
#print axioms Barratt.Sym.Cof.low_realize
#print axioms Barratt.Sym.Cof.low_exact
#print axioms Barratt.Sym.factor
#print axioms Barratt.Sym.Cech.decompose
#check Barratt.Sym.Q.generate_classes
#check Barratt.Sym.Q.beta_one
#print axioms Barratt.Sym.Ordered.primitive
#print axioms Barratt.Sym.Q.beta_add
#print axioms Barratt.Sym.Q.beta_well
#print axioms Barratt.Sym.Cof.delta_exact
#print axioms Barratt.Sym.Cof.delta_sq
#print axioms Barratt.Sym.Q.generate
#print axioms Barratt.Sym.Q.generate_classes
#print axioms Barratt.Sym.Q.beta_one
#check Barratt.Sym.Q.primary
#check Barratt.Sym.Q.sq8_beta1
#check Barratt.Sym.Q.detect
#print axioms Barratt.Sym.kStages
#print axioms Barratt.Sym.Flexible.onto
#print axioms Barratt.Sym.Q.square_beta_high
#print axioms Barratt.Sym.cartan
#print axioms Barratt.Sym.Q.polar_eight
#print axioms Barratt.Sym.Cof.prescribed
#print axioms Barratt.Sym.Q.primary
#print axioms Barratt.Sym.Q.sq8_beta1
#print axioms Barratt.Sym.Q.detect
#check Barratt.Sym.Theta.Data.theta_sum
#check Barratt.Sym.Theta.StageOne.polarization
#check Barratt.Sym.Theta.StageOne.compare
#check Barratt.Sym.Theta.StageOne.product_zero
#check Barratt.Sym.Attach.linear
#print axioms Barratt.Sym.Theta.relation_cls
#print axioms Barratt.Sym.Theta.Data.change
#print axioms Barratt.Sym.Theta.Data.exact_input
#print axioms Barratt.Sym.Q.interchange
#print axioms Barratt.Sym.Theta.Data.interchange
#print axioms Barratt.Sym.Q.bridge_inj
#print axioms Barratt.Sym.Grid.linear
#print axioms Barratt.Sym.Principal.descend
#print axioms Barratt.Sym.Attach.starts
#print axioms Barratt.Sym.Attach.Twist.comm
#print axioms Barratt.Sym.Theta.StageOne.first49
#print axioms Barratt.Sym.Q.polar_surj
#print axioms Barratt.Sym.Q.Pure.detect
#print axioms Barratt.Sym.Q.residual_zero
#print axioms Barratt.Sym.Theta.Data.theta_sum
#print axioms Barratt.Sym.Theta.StageOne.polarization
#print axioms Barratt.Sym.Theta.StageOne.compare
#print axioms Barratt.Sym.Theta.StageOne.product_zero
#print axioms Barratt.Sym.Attach.linear
#check Barratt.Sym.Zone.Test.tower
#check Barratt.Sym.Zone.Test.product
#check Barratt.AS.Cone.moore_one
#check Barratt.Pairing.cone_test
#check Barratt.Actual.eight_nonzero
#check Barratt.exists_eight_ne_one
#check Barratt.exists_eight_ne_zero
#check Barratt.witness
#print axioms Barratt.Sym.Zone.read_zero
#print axioms Barratt.Sym.Zone.evaluate
#print axioms Barratt.Sym.Zone.join_lift
#print axioms Barratt.Sym.Model.onto
#print axioms Barratt.Sym.Model.injective
#print axioms Barratt.Sym.Zone.start
#print axioms Barratt.Sym.Model.Transfer.boundary
#print axioms Barratt.Sym.Zone.Link.transfer
#print axioms Barratt.Sym.Zone.Link.resolve
#print axioms Barratt.Sym.Zone.next_stage
#print axioms Barratt.Sym.Zone.Test.hit
#print axioms Barratt.Sym.Zone.State.finish
#print axioms Barratt.Sym.Zone.Clears.theta
#print axioms Barratt.Sym.Zone.Choice.product
#print axioms Barratt.AS.sq_one_of_lift
#print axioms Barratt.AS.SqOneZero.sus
#print axioms Barratt.AS.SqOneZero.cone
#print axioms Barratt.Pairing.top_one
#print axioms Barratt.Sym.Zone.Test.tower
#print axioms Barratt.Sym.Zone.Test.product
#print axioms Barratt.AS.Cone.moore_one
#print axioms Barratt.Pairing.cone_test
#print axioms Barratt.Actual.eight_nonzero
#print axioms Barratt.exists_eight_ne_one
#print axioms Barratt.exists_eight_ne_zero
#print axioms Barratt.witness
#check Barratt.Height.onto_suspension
#check Barratt.Height.to_five
#check Barratt.Height.upper
#check Barratt.Height.half
#check Barratt.Height.exact_exponent
#print axioms Barratt.Height.collect
#print axioms Barratt.Height.Frame.power_word
#print axioms Barratt.Height.word_power
#print axioms Barratt.Height.pull_power
#print axioms Barratt.Height.bounded
#print axioms Barratt.Height.stage_power
#print axioms Barratt.Height.embed_inj
#print axioms Barratt.Height.avoid
#print axioms Barratt.Height.shorten
#print axioms Barratt.Height.compress
#print axioms Barratt.Height.map_power
#print axioms Barratt.Height.coherent
#print axioms Barratt.Height.Sheet.transport
#print axioms Barratt.Height.onto_eval
#print axioms Barratt.Height.from_families
#print axioms Barratt.Height.exact_order
#print axioms Barratt.Height.onto_suspension
#print axioms Barratt.Height.to_five
#print axioms Barratt.Height.upper
#print axioms Barratt.Height.half
#print axioms Barratt.Height.exact_exponent
#check Barratt.Fold.four
#check Barratt.Actual.order
#check Barratt.upper_sixteen
#check Barratt.exponent_sixteen
#check Barratt.identity_twice_nonzero
#check Barratt.identity_order
#check Barratt.identity_exact
#check Barratt.counterexample
#check Barratt.refutation
#check Barratt.four_cell
#print axioms Barratt.Fold.square
#print axioms Barratt.Fold.central
#print axioms Barratt.Fold.slide_double
#print axioms Barratt.Fold.coherent_sq
#print axioms Barratt.Fold.chart_collapse
#print axioms Barratt.Fold.turn_rel
#print axioms Barratt.Fold.coherent
#print axioms Barratt.Fold.cap_zero
#print axioms Barratt.Fold.ConeData.at_cap
#print axioms Barratt.Fold.contract_start
#print axioms Barratt.Fold.Coherent.null
#print axioms Barratt.Fold.carries
#print axioms Barratt.Fold.outer_null
#print axioms Barratt.Fold.four_homotopy
#print axioms Barratt.Fold.four
#print axioms Barratt.Actual.order
#print axioms Barratt.upper_sixteen
#print axioms Barratt.exponent_sixteen
#print axioms Barratt.identity_twice_nonzero
#print axioms Barratt.identity_order
#print axioms Barratt.identity_exact
#print axioms Barratt.counterexample
#print axioms Barratt.refutation
#print axioms Barratt.four_cell
#check Barratt.Paper.degree_four
#check Barratt.Paper.homeo
#check Barratt.Paper.exists_eight_ne_zero
#check Barratt.Paper.identity_order
#check Barratt.Paper.main
#check Barratt.Paper.smash_refutation
#print axioms Barratt.Paper.dimension
#print axioms Barratt.Paper.homeo_base
#print axioms Barratt.Paper.iso
#print axioms Barratt.Paper.eight_nonzero
#print axioms Barratt.Paper.order
#print axioms Barratt.Paper.exponent
#print axioms Barratt.Paper.suspension_base
#print axioms Barratt.Paper.adj_identity
#print axioms Barratt.Paper.identity_back
#print axioms Barratt.Paper.plane_pathConnected
#print axioms Barratt.Paper.degree_four
#print axioms Barratt.Paper.homeo
#print axioms Barratt.Paper.exists_eight_ne_zero
#print axioms Barratt.Paper.identity_order
#print axioms Barratt.Paper.main
#print axioms Barratt.Paper.smash_refutation
#check Barratt.Double.order
#check Barratt.Double.detects
#check Barratt.Double.power_not_null
#check Barratt.Double.strong_refutation
#check Barratt.Double.image_refutation
#check Barratt.Double.strong_map_refutation
#print axioms Barratt.Double.dimension
#print axioms Barratt.Double.null
#print axioms Barratt.Double.of_null
#print axioms Barratt.Double.test
#print axioms Barratt.Double.rep_class
#print axioms Barratt.Double.power_family
#print axioms Barratt.Double.eight_nonzero
#print axioms Barratt.Double.sixteen
#print axioms Barratt.Double.order
#print axioms Barratt.Double.detects
#print axioms Barratt.Double.power_not_null
#print axioms Barratt.Double.strong_refutation
#print axioms Barratt.Double.image_refutation
#print axioms Barratt.Double.strong_map_refutation
#check Barratt.Cohen.earliest
#check Barratt.Cohen.fourth_order
#check Barratt.Cohen.through
#check Barratt.Cohen.not_through
#check Barratt.Cohen.restricted_power_four
#print axioms Barratt.Cellular.Cap.remove
#print axioms Barratt.Cellular.Cells.approximate
#print axioms Barratt.Cellular.moore
#print axioms Barratt.Cellular.plane
#print axioms Barratt.Cellular.all_dimensions
#print axioms Barratt.Cellular.four_cells
#print axioms Barratt.Cellular.yCells
#print axioms Barratt.Cellular.zCells
#print axioms Barratt.Cellular.xCells
#print axioms Barratt.Cellular.reduce_dim
#print axioms Barratt.Cellular.to_four
#print axioms Barratt.Cellular.through_four
#print axioms Barratt.Cellular.stage_lower
#print axioms Barratt.Cohen.collect8
#print axioms Barratt.Cohen.three
#print axioms Barratt.Cohen.third
#print axioms Barratt.Cohen.fourth_ne
#print axioms Barratt.Cohen.restricted_power
#print axioms Barratt.Cohen.earliest
#print axioms Barratt.Cohen.fourth_order
#print axioms Barratt.Cohen.through
#print axioms Barratt.Cohen.not_through
#print axioms Barratt.Cohen.restricted_power_four
#check Barratt.Cohen.fourth
#check Barratt.Cohen.theta_rel
#check Barratt.Cohen.detected
#check Barratt.Cohen.theta4_order
#check Barratt.Cohen.threePairs_order
#print axioms Barratt.Cohen.six
#print axioms Barratt.Cohen.paired
#print axioms Barratt.Cohen.formula
#print axioms Barratt.Cohen.doubles
#print axioms Barratt.Cohen.Q_quot
#print axioms Barratt.Cohen.Q_below
#print axioms Barratt.Cohen.smash_rel
#print axioms Barratt.Cohen.clean_cls
#print axioms Barratt.Cohen.readL
#print axioms Barratt.Cohen.readM
#print axioms Barratt.Cohen.indexing
#print axioms Barratt.Cohen.sixWords_order
#print axioms Barratt.Cohen.theta4_six
#print axioms Barratt.Cohen.value
#print axioms Barratt.Cohen.nonzero
#print axioms Barratt.Cohen.fourth
#print axioms Barratt.Cohen.theta_rel
#print axioms Barratt.Cohen.detected
#print axioms Barratt.Cohen.theta4_order
#print axioms Barratt.Cohen.threePairs_order
#check Barratt.Cohen.pointed_fourth
#check Barratt.Cohen.pointed_detection
#print axioms Barratt.Cohen.point_iff
#print axioms Barratt.Cohen.stageCollar
#print axioms Barratt.Cohen.mark
#print axioms Barratt.Cohen.pointed_through
#print axioms Barratt.Cohen.pointed_third
#print axioms Barratt.Cohen.pointed_fourth
#print axioms Barratt.Cohen.pointed_detection
#check Barratt.Cohen.Shuffle.same_sphere
#check Barratt.Cohen.Shuffle.double_detected
#check Barratt.Cohen.Shuffle.exact_orders
#check Barratt.Cohen.Shuffle.looped_min
#print axioms Barratt.Cohen.Shuffle.shuffle
#print axioms Barratt.Cohen.Shuffle.shuffle_rel
#print axioms Barratt.Cohen.Shuffle.after_diagonal
#print axioms Barratt.Cohen.Shuffle.cancel
#print axioms Barratt.Cohen.Shuffle.surviving
#print axioms Barratt.Cohen.Shuffle.simple_four
#print axioms Barratt.Cohen.Shuffle.MY_order
#print axioms Barratt.Cohen.Shuffle.pulled_cancel
#print axioms Barratt.Cohen.Shuffle.first_square
#print axioms Barratt.Cohen.Second.spin_pow
#print axioms Barratt.Cohen.Shuffle.twice_lift
#print axioms Barratt.Cohen.Shuffle.second_ne
#print axioms Barratt.Cohen.Shuffle.same_sphere
#print axioms Barratt.Cohen.Shuffle.double_detected
#print axioms Barratt.Cohen.Shuffle.exact_orders
#print axioms Barratt.Cohen.Shuffle.looped_min
